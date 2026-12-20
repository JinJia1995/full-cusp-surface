import SpacingLimit
import GraphBound
import ChartData

/-!
# Growth of the physical derivative at a fixed terminal label

The derivative is evaluated in the physical chart, before running
along a label. Its product with J equals the longitudinal column.
This column has label one and is bounded on the compact graph region.
-/
namespace Cusp
open Frame Chain Normal FromGraph StripNorm Set Filter
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}

theorem FromGraph.ChartData.normal_product {q r : D → Q ι E} {x : D} {φ : D → ℝ}
    (h : ChartData e t a y b q r φ l U A U₀ x)
    (hq : ContDiff ℝ ∞ q) (hφ : ContDiff ℝ ∞ φ) (hj : 0 < (q x).2.1.1) :
    (q x).2.1.1 * ‖mixed e [a] U (graphMap e a l φ x)‖ = ‖longitudinal b (q x)‖ ∧
    1 ≤ ‖b.ℓ‖ * ‖longitudinal b (q x)‖ := by
  have hp := h.physical
  have hd := (contDiff_infty_iff_fderiv.mp hφ).1 x
  obtain ⟨ht,ha,hy⟩ := graphMap_directions hd hp.time hp.label hp.transverse
  have he := (physical_derivatives (graphMap_deriv e a l hd).differentiableAt
    hp.solution.self_of_nhds.1 hp.pull ht ha hy).2.1
  rw [h.state_a.eq_of_nhds,h.phi_a.eq_of_nhds,Function.comp_apply] at he
  have hu : b.ℓ (longitudinal b (q x)) = 1 := by
    rw [longitudinal,map_add,map_smul,(h.fixed hq hj.ne').self_of_nhds,
      smul_zero,add_zero,h.normalized.self_of_nhds]
  constructor
  · rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hj]
  · simpa only [hu,norm_one] using b.ℓ.le_opNorm (longitudinal b (q x))

variable {K W : Set (Q ι E)}

theorem NormalRows.Region.longitudinal_bound (p : NormalRows.Region b K W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖longitudinal b z‖ ≤ B := by
  have hc : ContinuousOn (longitudinal b) K := by
    intro z hz
    have hr : ContinuousAt (fun w : Q ι E => b.R (Symbols.uk w)) z :=
      (p.smooth z (p.inside hz)).R.continuousAt.comp (x := z)
        (continuousAt_id.fst.prodMk continuousAt_id.snd.fst.snd)
    exact (hr.add (continuousAt_id.snd.fst.fst.smul
      continuousAt_id.snd.snd.fst)).continuousWithinAt
  obtain ⟨B,hB⟩ := p.compact.exists_bound_of_continuousOn hc
  exact ⟨max B 0,le_max_right _ _,fun z hz => (hB z hz).trans (le_max_left _ _)⟩

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {t₀ T c : ℝ}
  {X : ℝ → Ω → D} {q r : ℝ → D → Q ι E} {φ : ℝ → D → ℝ}

/-- The physical state U is fixed. Only the smooth extensions of its
graph description are allowed to change from slice to slice. -/
theorem StripNorm.SpacingPath.normal_rate (p : SpacingPath J μ t₀ T c)
    (hgap : ¬ ∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ μ s)
    (reg : NormalRows.Region b K W)
    (hq : ∀ s ∈ Ico t₀ T, ContDiff ℝ ∞ (q s))
    (hφ : ∀ s ∈ Ico t₀ T, ContDiff ℝ ∞ (φ s))
    (hk : ∀ s ∈ Ico t₀ T, ∀ z, q s (X s z) ∈ K)
    (hj : ∀ s ∈ Ico t₀ T, ∀ z, (q s (X s z)).2.1.1 = J s z)
    (hc : ∀ s ∈ Ico t₀ T, ∀ z, ChartData e t a y b (q s) (r s) (φ s) l U A U₀ (X s z)) :
    let D₁ := fun s z => ‖mixed e [a] U (graphMap e a l (φ s) (X s z))‖
    ∃ (G : Ω → ℝ) (z : Ω) (B : ℝ), Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧
      G z = 0 ∧ 0 ≤ B ∧ Tendsto (fun s => D₁ s z) (𝓝[<] T) atTop ∧
      ∀ s ∈ Ico t₀ T, 1 ≤ ‖b.ℓ‖ * (((1+1/20)*c) * (T-s)) * D₁ s z ∧
        ∀ x, (c * (T-s)) * D₁ s x ≤ B := by
  intro D₁
  obtain ⟨G,hG,ht,_,z,hz,hr⟩ := p.contact hgap
  obtain ⟨B,hB,hu⟩ := reg.longitudinal_bound
  have relate (s : ℝ) (hs : s ∈ Ico t₀ T) (x : Ω) :
      J s x * D₁ s x = ‖longitudinal b (q s (X s x))‖ ∧
      1 ≤ ‖b.ℓ‖ * ‖longitudinal b (q s (X s x))‖ := by
    rw [← hj s hs x]
    exact (hc s hs x).normal_product (hq s hs) (hφ s hs) (by rw [hj s hs]; exact p.pos s hs x)
  have lower (s : ℝ) (hs : s ∈ Ico t₀ T) :
      1 ≤ ‖b.ℓ‖ * (((1+1/20)*c) * (T-s)) * D₁ s z := by
    obtain ⟨he,hl⟩ := relate s hs z
    rw [← he,← mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr s hs).2.2 (norm_nonneg _)) (norm_nonneg _))
  refine ⟨G,z,B,hG,ht,hz,hB,?_,fun s hs => ⟨lower s hs,fun x => ?_⟩⟩
  · apply tendsto_atTop.2
    intro M
    have hsmall : Tendsto (fun s => ‖b.ℓ‖ * (((1+1/20)*c) * (T-s)) * M) (𝓝[<] T) (𝓝 0) := by
      have hct : Continuous (fun s => ‖b.ℓ‖ * (((1+1/20)*c) * (T-s)) * M) := by fun_prop
      simpa using hct.continuousAt.continuousWithinAt
        (x := T) (s := Iio T) |>.tendsto
    filter_upwards [Ico_mem_nhdsLT p.before,hsmall.eventually (gt_mem_nhds zero_lt_one)]
      with s hs hm
    by_contra! hlt
    have hpos := p.speed
    have hsub := sub_pos.mpr hs.2
    exact (not_lt_of_ge (lower s hs)) ((mul_le_mul_of_nonneg_left hlt.le
      (show 0 ≤ ‖b.ℓ‖ * (((1+1/20)*c) * (T-s)) by positivity)).trans_lt hm)
  · have hmin := (hr s hs).1.trans ((p.minimum s hs).2 ⟨x,rfl⟩)
    exact (mul_le_mul_of_nonneg_right hmin (norm_nonneg _)).trans
      ((relate s hs x).1.le.trans (hu _ (hk s hs x)))

end
end Cusp
