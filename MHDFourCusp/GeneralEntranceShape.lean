import MHDFourCusp.GeneralEntranceDisplacement

/-!
# Two-sided bounds on the pressure spacing in terms of the original labels
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}


/-- Comparison of the quadratic spacings before and after an
additive error of size ε² times the remaining travel time. -/
theorem compare_square {s M : ℝ} (he : ε ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1)
    (h : |y| ≤ M*(|a|+ε^2*s)) :
    ε*s+y^2 ≤ (1+2*M^2)*(ε*s+a^2) := by
  have drift : (ε^2*s)^2 ≤ ε*s := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul (pow_le_of_le_one he.1.le he.2 (by decide : 2*2 ≠ 0))
      (pow_le_of_le_one hs.1.le hs.2 (by decide : 2 ≠ 0)) (sq_nonneg _) he.1.le
  have price := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at price
  have main : (|a|+ε^2*s)^2 ≤ 2*(ε*s+a^2) := by
    nlinarith only [sq_nonneg (|a|-ε^2*s),drift,sq_abs a]
  linarith only [price,mul_le_mul_of_nonneg_left main (sq_nonneg M),sq_nonneg a]

theorem reciprocal_bounds {v L : ℝ} (hv : 0 < v) (hl : 0 < L) (h : v⁻¹ ≤ L) :
    1/L ≤ v := by
  rw [div_le_iff₀ hl,mul_comm]
  exact (div_le_iff₀ hv).mp (by rwa [one_div])

theorem Calibrated.quadratic (h : Calibrated J i b d) :
    1/(4*J) ≤ min (d.k/2) (d.curvature/4) ∧
    max (3*d.k/2) (3*d.curvature/4) ≤ 2*J ∧ 1/(2*J) ≤ ratio i d/2 ∧ 3*ratio i d/2 ≤ 2*J := by
  have hj := zero_lt_one.trans h.one
  have hk := reciprocal_bounds d.k_pos hj h.duration
  have hc := reciprocal_bounds d.curvature_pos hj h.bend
  have hl := reciprocal_bounds (ratio_pos i d) hj h.inverse
  have four : 1/(4*J) = 1/J/4 := by rw [div_div,mul_comm J]
  have two : 1/(2*J) = 1/J/2 := by rw [div_div,mul_comm J]
  rw [four,two]
  refine ⟨le_min ?_ ?_,max_le ?_ ?_,?_,?_⟩
  · linarith only [hk,d.k_pos]
  · linarith only [hc]
  · linarith only [h.compression,hj]
  · linarith only [h.curve,hj]
  · linarith only [hl]
  · linarith only [h.length,hj]

def quadraticCost (B J : ℝ) := 8*J^2*(1+2*(movement B J)^2)

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.cost_pos : 0 < quadraticCost B J := by
  have hj := zero_lt_one.trans h.cost.one
  unfold quadraticCost
  positivity

theorem Inlet.before_change (hq : q ∈ opening J r t) :
    let y := pressureMap i b ε a r d U z q
    let m := ε*(t-q.1)+(y.2-a)^2
    m/(8*J^2) ≤ planeGap i b ε a r d U z q ∧ planeGap i b ε a r d U z q ≤ 8*J^2*m := by
  intro y m
  have ht := sub_pos.mpr hq.1.2
  have he := h.band.amplitude
  have hm : 0 ≤ m := add_nonneg (mul_pos he ht).le (sq_nonneg _)
  have hj := zero_lt_one.trans h.cost.one
  have ray := h.band.quadratic h.face (show q.1 ∈ Ico (t-w) t from
    ⟨(sub_le_sub_left h.radius.2 t).trans hq.1.1.le,hq.1.2⟩) (h.original hq).1
  obtain ⟨a₀,a₁,b₀,b₁⟩ := h.cost.quadratic
  have lo : 1/(4*J)*m ≤ spacing (X U i) y :=
    (mul_le_mul_of_nonneg_right a₀ hm).trans ray.1
  have hi : spacing (X U i) y ≤ 2*J*m := ray.2.trans (mul_le_mul_of_nonneg_right a₁ hm)
  have jac₀ := h.jac_bounds hq
  rw [h.spacing_formula hq]
  constructor
  · rw [le_div_iff₀ (h.jac_pos hq)]
    apply le_trans _ lo
    apply (mul_le_mul_of_nonneg_left (jac₀.2.trans b₁) (show 0 ≤ m/(8*J^2) by positivity)).trans_eq
    field_simp
    ring
  · rw [div_le_iff₀ (h.jac_pos hq)]
    apply hi.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (b₀.trans jac₀.1) (show 0 ≤ 8*J^2*m by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 2*J)]
    linarith only [show 0 ≤ J^2*m by positivity]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.compare_square
#print axioms MHDFourCusp.MHD.General.reciprocal_bounds
#print axioms MHDFourCusp.MHD.General.Calibrated.quadratic
#print axioms MHDFourCusp.MHD.General.Inlet.cost_pos
#print axioms MHDFourCusp.MHD.General.Inlet.before_change
