import MHDFourCusp.Localization
import MHDFourCusp.FirstContact

/-!
# From the spacings on regular truncations to the corrected first time

The open region may have different label intervals at different times.
The common central rectangle is the only one on which we require continuous
traces at the top. The pointwise expansions are imposed strictly below it.
The continuation criterion and the existence of that rectangle remain
inputs from the PDE.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

/-- A regular region, truncated at the prescribed upper cap or earlier
if no positive uniform lower bound on the spacing persists. -/
structure Region (d : Profile) (S : Set ℝ) (D δ r ε T : ℝ)
    (U : Set (ℝ × ℝ)) (J X : ℝ → ℝ → ℝ) : Prop where
  start : d.time ε - δ < T
  cap : T ≤ d.time ε + δ
  times : ∀ p ∈ U, p.1 ∈ Ico (d.time ε - δ) T
  labels : ∀ p ∈ U, p.2 ∈ S
  common : Ico (d.time ε - δ) T ×ˢ Icc (d.a₀ - r) (d.a₀ + r) ⊆ U
  positive : ∀ p ∈ U, 0 < J p.1 p.2
  spacing : ∀ p ∈ U, d.Spacing D ε p.1 p.2 (J p.1 p.2)
  position : ∀ p ∈ U, d.Position D ε p.1 p.2 (X p.1 p.2)
  continuation : ∀ v : ℝ, 0 < v → (∀ p ∈ U, v ≤ J p.1 p.2) → d.time ε + δ ≤ T
  closedJ : ContinuousOn (Function.uncurry J)
    (Icc (d.time ε - δ) T ×ˢ Icc (d.a₀ - r) (d.a₀ + r))
  closedX : ContinuousOn (Function.uncurry X)
    (Icc (d.time ε - δ) T ×ˢ Icc (d.a₀ - r) (d.a₀ + r))

variable {d : Profile} {S : Set ℝ} {η K D δ r ε T : ℝ}
  {U : Set (ℝ × ℝ)} {J X : ℝ → ℝ → ℝ}

theorem Region.within (h : d.Region S D δ r ε T U J X)
    {t : ℝ} (ht : t ∈ Ico (d.time ε - δ) T) : |t-d.time ε| ≤ δ := by
  rw [abs_le]
  constructor <;> linarith only [h.cap, ht.1, ht.2]

/-- An interior estimate extends to the top by continuity on the central
rectangle. No estimate on the closed top is included in the hypotheses. -/
theorem Region.terminal_position (h : d.Region S D δ r ε T U J X)
    {a : ℝ} (ha : a ∈ Icc (d.a₀ - r) (d.a₀ + r)) :
    d.Position D ε T a (X T a) := by
  have ht : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t => (t,a)) (𝓝[<] T)
      (𝓝[Icc (d.time ε - δ) T ×ˢ Icc (d.a₀ - r) (d.a₀ + r)] (T,a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds tendsto_const_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
    exact ⟨Ioo_subset_Icc_self hs,ha⟩
  have hx : Tendsto (fun s => X s a) (𝓝[<] T) (𝓝 (X T a)) :=
    (h.closedX (T,a) ⟨right_mem_Icc.mpr h.start.le,ha⟩).tendsto.comp hp
  have hmodel : Tendsto (fun s => a + d.c*s + ε*s*d.V a) (𝓝[<] T)
      (𝓝 (a + d.c*T + ε*T*d.V a)) := by
    exact (tendsto_const_nhds.add (ht.const_mul _)).add ((ht.const_mul _).mul_const _)
  refine le_of_tendsto (hx.sub hmodel).abs ?_
  filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
  exact h.position (s,a) (h.common ⟨Ioo_subset_Ico_self hs,ha⟩)

/-- At fixed δ and r a single smallness threshold works for every
available truncation. -/
theorem Control.windows (h : d.Control S η K) (hD : 0 ≤ D) (hδ : 0 < δ) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w : Window,
      w.t₀ = d.time ε ∧ w.a₀ = d.a₀ ∧ w.δ = δ ∧ w.r = r ∧ w.ε = ε ∧
      w.k = d.k ∧ w.η = η/2 ∧ w.C = d.lowerCost η K D δ ∧
      ∀ T U J X, d.Region S D δ r ε T U J X → Truncation w T U J := by
  let C := d.lowerCost η K D δ
  have hc : 0 ≤ C := h.lower_nonneg hD hδ.le
  have hη := half_pos h.positive
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), C*ε < d.k*δ := by
    have ht : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] 0) (𝓝 0) := by
      have hfun : Continuous (fun ε : ℝ => C*ε) := by fun_prop
      simpa using (hfun.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact ht.eventually (gt_mem_nhds (mul_pos d.k_pos hδ))
  have hn : ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*C*ε^2 < η/2*r^2 := by
    have ht : Tendsto (fun ε : ℝ => 2*C*ε^2) (𝓝[>] 0) (𝓝 0) := by
      have hfun : Continuous (fun ε : ℝ => 2*C*ε^2) := by fun_prop
      simpa using (hfun.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact ht.eventually (gt_mem_nhds (mul_pos hη (by positivity)))
  filter_upwards [hh,hn,self_mem_nhdsWithin] with ε ha hb hε
  change 0 < ε at hε
  let w : Window := ⟨d.time ε, d.a₀, δ, r, ε, d.k, η/2, C,
    hr, hε, d.k_pos, hη, hc, ha, hb⟩
  refine ⟨w, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro T U J X he
  refine ⟨he.start, he.times, he.common, he.positive, ?_, ?_, he.continuation, he.closedJ⟩
  · intro t ht
    exact (h.local_bounds hD hε (he.within ht)).2.1 _
      (he.spacing (t,d.a₀) (he.common ⟨ht,w.center⟩))
  · intro p hp
    exact (h.local_bounds hD hε (he.within (he.times p hp))).1 _
      (he.labels _ hp) _ (he.spacing _ hp)

/-- The two-term prediction for time and position and the first-order
localization of the initial label. The constants and the amplitude threshold
precede the choice of truncation. -/
theorem corrected_contact (d : Profile) (hS : IsCompact S) (hv : Convex ℝ S)
    (hm : d.a₀ ∈ S) (hD : 0 ≤ D) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ T U J X,
      d.Region S D δ r ε T U J X →
        T < d.time ε + δ ∧ ∃ a ∈ Ioo (d.a₀-r) (d.a₀+r), J T a = 0 ∧ deriv (J T) a = 0 ∧
          |T - d.time ε| + |a - d.a₀| + |X T a - d.position ε| ≤ C * ε := by
  obtain ⟨η,K,h⟩ := d.control hS hv hm
  let B := d.lowerCost η K D δ
  let Cₜ := B / d.k
  let Cₐ := Real.sqrt (2 * B / (η/2))
  let Cₓ := d.positionCost K D δ * (Cₐ + 1) + |d.c| * Cₜ
  have hB : 0 ≤ B := h.lower_nonneg hD hδ.le
  have hη := half_pos h.positive
  have hₜ : 0 ≤ Cₜ := div_nonneg hB d.k_pos.le
  have hₐ : 0 ≤ Cₐ := Real.sqrt_nonneg _
  have hₚ : 0 ≤ d.positionCost K D δ := by
    have hK := h.bound
    have ht := d.minimum.time_pos
    have hl := h.local_nonneg hD hδ.le
    unfold positionCost
    positivity
  have hₓ : 0 ≤ Cₓ := by unfold Cₓ; positivity
  refine ⟨Cₜ+Cₐ+Cₓ+1, by positivity, ?_⟩
  filter_upwards [h.windows hD hδ hr, self_mem_nhdsWithin] with ε hw hε
  change 0 < ε at hε
  obtain ⟨w,ht₀,ha₀,hδ',hr',he,hk,hη',hc,htr⟩ := hw
  intro T U J X hreg
  have hh := htr T U J X hreg
  have hearly := hh.before_cap
  rw [ht₀,hδ'] at hearly
  obtain ⟨a,ha,hzero⟩ := hh.contact
  have hin := hh.interior_zero ha hzero
  rw [ha₀,hr'] at hin
  refine ⟨hearly, a, hin, hzero, hh.stationary ha hzero, ?_⟩
  obtain ⟨hT,hl⟩ := hh.location ha hzero
  rw [hk,ht₀,hc,he] at hT
  rw [hη',ha₀,hc,he] at hl
  have htime : |T - d.time ε| ≤ Cₜ * ε := by
    unfold Cₜ
    rw [div_mul_eq_mul_div, le_div_iff₀' d.k_pos]
    exact hT
  have hlabel : |a - d.a₀| ≤ Cₐ * ε := by
    rw [← abs_of_nonneg (mul_nonneg hₐ hε.le), ← sq_le_sq, mul_pow]
    unfold Cₐ
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' hη]
    exact hl
  have hac := Ioo_subset_Icc_self hin
  have has : a ∈ S := hreg.labels (d.time ε - δ, a)
    (hreg.common ⟨left_mem_Ico.mpr hreg.start,hac⟩)
  have hΔ : |T - d.time ε| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith only [hearly, hreg.start]
  have hp := h.local_position has hD hε rfl hΔ (hreg.terminal_position hac)
  have hpos : |X T a - d.position ε| ≤ Cₓ * ε := by
    have ht := mul_le_mul_of_nonneg_left htime (abs_nonneg d.c)
    have hx := mul_le_mul_of_nonneg_left hlabel hₚ
    have heq := abs_add_le (X T a - d.position ε - d.c * (T - d.time ε)) (d.c * (T - d.time ε))
    rw [sub_add_cancel, abs_mul] at heq
    unfold Cₓ
    linarith only [hp,heq,ht,hx]
  linarith only [hpos,htime,hlabel,hε]

end
end MHDFourCusp.Localization.Profile
