import MHDFourCusp.GeneralEntranceSpacing

/-!
# Bidirectional bounds on the displacement of pressure labels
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


/-- One cost suffices for displacements in either system of labels. -/
def movement (B J : ℝ) := 2*J*(1+B)

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.movement_pos : 0 < movement B J :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans h.cost.one)) (add_pos zero_lt_one h.price)

theorem Inlet.original_distance (hq : q ∈ opening J r t) :
    |originalLabel i b ε a r d U z q-a| ≤ movement B J*(|q.2|+ε^2*(t-q.1)) := by
  let q' := (q.1,q.2/ratio i d)
  have hu : q'.1 ∈ Ico (t-r) t := Ioo_subset_Ico_self hq.1
  have central : a ∈ Icc (a-r) (a+r) :=
    ⟨sub_le_self _ h.radius.1.le,le_add_of_nonneg_right h.radius.1.le⟩
  have step := h.strip.displacement (q := q') hu (h.room_label hq.2).le central
  have cost : |q'.2| ≤ |q.2| *J := by
    change |q.2/ratio i d| ≤ _
    rw [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr (ratio_pos i d))]
    exact mul_le_mul_of_nonneg_left h.cost.inverse (abs_nonneg _)
  have fresh := h.band.center_price h.bg h.order h.tip h.cost.reciprocal
    (show q'.1 ∈ Ico (t-w) t from ⟨(sub_le_sub_left h.radius.2 t).trans hu.1,hu.2⟩)
  apply step.trans
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add cost fresh))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  change 2*(|q.2| *J+B*ε^2*(t-q.1)*J) ≤ _
  have hJ := zero_lt_one.trans h.cost.one
  have hB := h.price
  have ht := sub_pos.mpr hq.1.2
  unfold movement
  linarith only [show 0 ≤ B*J*|q.2| by positivity,show 0 ≤ J*ε^2*(t-q.1) by positivity]

theorem Inlet.pressure_distance (hq : q ∈ opening J r t) :
    |q.2| ≤ movement B J*(|originalLabel i b ε a r d U z q-a|+ε^2*(t-q.1)) := by
  let y := originalLabel i b ε a r d U z q
  have eq : mark i b ε U z (q.1,y) = q.2 :=
    (h.leaf (Ioo_subset_Ico_self hq.1) hq.2).2.2.1
  have hu : q.1 ∈ Ico (t-w) t :=
    ⟨(sub_le_sub_left h.radius.2 t).trans hq.1.1.le,hq.1.2⟩
  obtain ⟨_,_,inc,_⟩ := h.tip.data
  have step := (h.band.read_pressure h.bg h.order inc hu (h.original hq).1).1
  have price : |mark i b ε U z (q.1,y)| ≤ (B*(|y-a|+ε^2*(t-q.1)))*J := by
    apply divide_charge h.band.amplitude _ h.cost.cost
    exact step.trans_eq (by unfold y; ring)
  rw [eq] at price
  have hp := zero_lt_one.trans h.cost.one
  have hB := h.price
  apply price.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (show B*J ≤ movement B J by
    unfold movement; nlinarith only [mul_pos hB hp,hp])
    (add_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2.le)))

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Inlet.movement_pos
#print axioms MHDFourCusp.MHD.General.Inlet.original_distance
#print axioms MHDFourCusp.MHD.General.Inlet.pressure_distance
