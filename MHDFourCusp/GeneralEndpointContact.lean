import MHDFourCusp.PlaneEndpoint

/-!
# A truncation and its first zero with explicit amplitude tests

The positivity and continuation conditions concern the same nonrectangular
region. No terminal estimate and no ordering of heights is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7800
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

variable {d : Profile} {S : Set ℝ} {η K D δ r ε T : ℝ}
  {U : Set (ℝ × ℝ)} {J X v G A : Scalar}

def contactCost (d : Profile) (η K D δ : ℝ) : ℝ :=
  let B := d.lowerCost η K D δ
  let Ct := B / d.k
  let Ca := Real.sqrt (2 * B / (η/2))
  Ct + Ca + (d.positionCost K D δ * (Ca + 1) + |d.c| * Ct) + 1

theorem Control.truncate_at (h : d.Control S η K) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hr : 0 < r) (hε : 0 < ε)
    (ha : d.lowerCost η K D δ * ε < d.k*δ)
    (hb : 2*d.lowerCost η K D δ * ε^2 < η/2*r^2)
    (he : d.Region S D δ r ε T U J X) :
    Truncation ⟨d.time ε,d.a₀,δ,r,ε,d.k,η/2,d.lowerCost η K D δ,
      hr,hε,d.k_pos,half_pos h.positive,h.lower_nonneg hD hδ.le,ha,hb⟩ T U J := by
  let w : Window := ⟨d.time ε,d.a₀,δ,r,ε,d.k,η/2,d.lowerCost η K D δ,
    hr,hε,d.k_pos,half_pos h.positive,h.lower_nonneg hD hδ.le,ha,hb⟩
  change Truncation w T U J
  refine ⟨he.start, he.times, he.common, he.positive, ?_, ?_, he.continuation, he.closedJ⟩
  · intro t ht
    exact (h.local_bounds hD hε (he.within ht)).2.1 _
      (he.spacing (t,d.a₀) (he.common ⟨ht,w.center⟩))
  · intro p hp
    exact (h.local_bounds hD hε (he.within (he.times p hp))).1 _
      (he.labels _ hp) _ (he.spacing _ hp)

theorem Control.contact_at (h : d.Control S η K) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hr : 0 < r) (hε : 0 < ε)
    (ha' : d.lowerCost η K D δ * ε < d.k*δ)
    (hb' : 2*d.lowerCost η K D δ * ε^2 < η/2*r^2)
    (hreg : d.Region S D δ r ε T U J X) :
    T < d.time ε + δ ∧ ∃ a ∈ Ioo (d.a₀-r) (d.a₀+r), J T a = 0 ∧ deriv (J T) a = 0 ∧
      |T - d.time ε| + |a - d.a₀| + |X T a - d.position ε| ≤ d.contactCost η K D δ * ε := by
  let B := d.lowerCost η K D δ
  let Cₜ := B / d.k
  let Cₐ := Real.sqrt (2 * B / (η/2))
  let Cₓ := d.positionCost K D δ * (Cₐ + 1) + |d.c| * Cₜ
  have hB : 0 ≤ B := h.lower_nonneg hD hδ.le
  have hη := half_pos h.positive
  have hₐ : 0 ≤ Cₐ := Real.sqrt_nonneg _
  have hₚ : 0 ≤ d.positionCost K D δ := by
    have hK := h.bound
    have ht := d.minimum.time_pos
    have hl := h.local_nonneg hD hδ.le
    unfold positionCost
    positivity
  have hh := h.truncate_at hD hδ hr hε ha' hb' hreg
  have hearly : T < d.time ε + δ := hh.before_cap
  obtain ⟨a,ha,hzero⟩ := hh.contact
  have hin : a ∈ Ioo (d.a₀-r) (d.a₀+r) := hh.interior_zero ha hzero
  refine ⟨hearly,a,hin,hzero,hh.stationary ha hzero,?_⟩
  change _ ≤ (Cₜ+Cₐ+Cₓ+1)*ε
  obtain ⟨hT,hl⟩ := hh.location ha hzero
  change d.k * |T - d.time ε| ≤ B * ε at hT
  change η/2 * (a-d.a₀)^2 ≤ 2*B*ε^2 at hl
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
#print axioms MHDFourCusp.Localization.Profile.Control.contact_at
