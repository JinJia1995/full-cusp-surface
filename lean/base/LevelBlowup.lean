import LevelInterval

/-!
# Physical derivative blowup along a contact label

Take the physical point of the selected inverse at the right endpoint
of each regular prefix. Its projected longitudinal derivative is the
reciprocal of the common spacing. The two estimates for the spacing
therefore give two projected bounds and a lower bound for the full
physical derivative. The endpoint filter is nontrivial and its time
coordinate approaches the first contact from below.
-/
namespace Cusp.StripNorm
open Set Filter Frame FromGraph Normal Chain
open scoped Topology
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {X : ℝ → Ω → D} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D}
  {t₀ T Tmax c : ℝ}

structure Breakdown
    (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ period t₀ v)
    (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (z : Ω) (c : ℝ) : Prop where
  nontrivial : (atTop : Filter (Ico t₀ (min T Tmax))).NeBot
  approach : Tendsto (fun v : Ico t₀ (min T Tmax) => (v : ℝ)) atTop (𝓝[<] T)
  projection : 0 < ‖b.ℓ‖
  slope : ∀ v : Ico t₀ (min T Tmax),
    let p := branchSlope e a l b (h v).u (X v z) ((g v).φ (X v z))
    1 / (((1+1/20)*c)*(T-v)) ≤ p ∧ p ≤ 1 / (c*(T-v))
  norm_lower : ∀ v : Ico t₀ (min T Tmax),
    1 / ((‖b.ℓ‖*((1+1/20)*c))*(T-v)) ≤
      ‖directional e a (h v).u (graphMap e a l (g v).φ (X v z))‖
  slope_diverges : Tendsto (fun v : Ico t₀ (min T Tmax) =>
    branchSlope e a l b (h v).u (X v z) ((g v).φ (X v z))) atTop atTop
  diverges : Tendsto (fun v : Ico t₀ (min T Tmax) =>
    ‖directional e a (h v).u (graphMap e a l (g v).φ (X v z))‖) atTop atTop

/-- The prefix parameter supplies a genuine approach to T from below. -/
theorem contact_approach (hT : t₀ < T) (late : T < Tmax) :
    Tendsto (fun v : Ico t₀ (min T Tmax) => (v : ℝ)) atTop (𝓝[<] T) := by
  have below (v : Ico t₀ (min T Tmax)) : (v : ℝ) < T :=
    (lt_min_iff.mp v.property.2).1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨?_,?_⟩,Eventually.of_forall below⟩
  · intro d hd
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hT hd)
    let w : Ico t₀ (min T Tmax) :=
      ⟨s,(le_max_left _ _).trans hs.le,lt_min hs' (hs'.trans late)⟩
    filter_upwards [eventually_ge_atTop w] with v hv
    exact ((le_max_right _ _).trans_lt hs).trans_le (show s ≤ (v : ℝ) from hv)
  · exact fun _ hd => Eventually.of_forall fun v => (below v).trans hd

theorem contact_diverges {F : Ico t₀ (min T Tmax) → ℝ}
    (approach : Tendsto (fun v : Ico t₀ (min T Tmax) => (v : ℝ)) atTop (𝓝[<] T))
    (hc : 0 < c) (lower : ∀ v : Ico t₀ (min T Tmax), 1 / (c*(T-v)) ≤ F v) :
    Tendsto F atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have small : Tendsto (fun v : Ico t₀ (min T Tmax) => M * (c*(T-v))) atTop (𝓝 0) := by
    have h : Continuous (fun s : ℝ => M * (c*(T-s))) := by fun_prop
    have ht : Tendsto (fun s : ℝ => M * (c*(T-s))) (𝓝[<] T) (𝓝 0) := by
      simpa using h.continuousAt.continuousWithinAt (x := T) (s := Iio T) |>.tendsto
    exact ht.comp approach
  filter_upwards [small.eventually (gt_mem_nhds zero_lt_one)] with v hv
  have hp := mul_pos hc (sub_pos.mpr (lt_min_iff.mp v.property.2).1)
  exact ((le_div_iff₀ hp).mpr (le_of_lt hv)).trans (lower v)

set_option maxHeartbeats 1200000 in
theorem Realizes.blowup
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax}
    {J : ℝ → Ω → ℝ} (ok : ∀ v, Realizes (h v) (g v))
    (agree : ∀ v : Ico t₀ (min T Tmax), ∀ τ ∈ Icc t₀ (v : ℝ), graphJ (g v).q X τ = J τ)
    (hT : t₀ < T) (late : T < Tmax) (hc : 0 < c) (z : Ω)
    (rates : ∀ s ∈ Ico t₀ T, c*(T-s) ≤ J s z ∧ J s z ≤ ((1+1/20)*c)*(T-s)) :
    Breakdown h g z c := by
  let v₀ : Ico t₀ (min T Tmax) := ⟨t₀,le_rfl,lt_min hT (hT.trans late)⟩
  letI : Nonempty (Ico t₀ (min T Tmax)) := ⟨v₀⟩
  let K := (1+1/20)*c
  have hK : 0 < K := by unfold K; positivity
  let P := fun v : Ico t₀ (min T Tmax) =>
    branchSlope e a l b (h v).u (X v z) ((g v).φ (X v z))
  let D₁ := fun v : Ico t₀ (min T Tmax) =>
    directional e a (h v).u (graphMap e a l (g v).φ (X v z))
  have early (v : Ico t₀ (min T Tmax)) : (v : ℝ) < T :=
    (lt_min_iff.mp v.property.2).1
  have slope (v : Ico t₀ (min T Tmax)) :
      1 / (K*(T-v)) ≤ P v ∧ P v ≤ 1 / (c*(T-v)) := by
    have hv : (v : ℝ) ∈ Icc t₀ (v : ℝ) := ⟨v.property.1,le_rfl⟩
    have eq : J v z = (P v)⁻¹ := by
      rw [← agree v v hv]
      exact ((ok v).inverse v hv z).2
    have inverse : P v = (J v z)⁻¹ := by rw [eq,inv_inv]
    obtain ⟨low,high⟩ := rates v ⟨v.property.1,early v⟩
    have pos := mul_pos hc (sub_pos.mpr (early v))
    rw [inverse,one_div,one_div]
    exact ⟨inv_anti₀ (pos.trans_le low) high,inv_anti₀ pos low⟩
  have proj (v : Ico t₀ (min T Tmax)) : 1 / (K*(T-v)) ≤ ‖b.ℓ‖ * ‖D₁ v‖ := by
    have bound : P v ≤ ‖b.ℓ‖ * ‖D₁ v‖ :=
      (le_abs_self (b.ℓ (D₁ v))).trans (b.ℓ.le_opNorm (D₁ v))
    exact (slope v).1.trans bound
  have hℓ : 0 < ‖b.ℓ‖ := by
    have pos : 0 < ‖b.ℓ‖ * ‖D₁ v₀‖ :=
      (one_div_pos.mpr (mul_pos hK (sub_pos.mpr (early v₀)))).trans_le (proj v₀)
    exact pos_of_mul_pos_left pos (norm_nonneg _)
  have lower (v : Ico t₀ (min T Tmax)) :
      1 / ((‖b.ℓ‖*K)*(T-v)) ≤ ‖D₁ v‖ := by
    rw [mul_assoc ‖b.ℓ‖,mul_comm ‖b.ℓ‖,← div_div,div_le_iff₀ hℓ,mul_comm ‖D₁ v‖]
    exact proj v
  have ht := contact_approach hT late
  exact ⟨inferInstance,ht,hℓ,slope,lower,
    contact_diverges (F := P) ht hK (fun v => (slope v).1),
    contact_diverges (F := fun v => ‖D₁ v‖) ht (mul_pos hℓ hK) lower⟩

end
end Cusp.StripNorm
