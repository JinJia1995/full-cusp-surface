import MHDFourCusp.GeneralEntrancePressure
import MHDFourCusp.PressureInverse

/-!
# Calibration by the actual principal compression of each family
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


def pivot (i : Family) (b : ℝ) (d : Localization.Profile) :=
  d.P d.a₀ / genuine i (background b)

def ratio (i : Family) (d : Localization.Profile) := d.k/i.k

theorem ratio_pos (i : Family) (d : Localization.Profile) : 0 < ratio i d :=
  div_pos d.k_pos i.k_pos

theorem pivot_eq (i : Family) (b : ℝ) (d : Localization.Profile) :
    pivot i b d = gauge i b * ratio i d := by
  unfold pivot gauge ratio Localization.Profile.k
  have h : -i.k * (-d.P d.a₀ / i.k) = d.P d.a₀ := by
    rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ i.k_pos.ne']
  rw [div_mul_eq_mul_div,h]

theorem pivot_ne (hb : b ∈ fields) (i : Family) (d : Localization.Profile) :
    pivot i b d ≠ 0 := by
  rw [pivot_eq]
  exact mul_ne_zero (gauge_ne i hb) (ratio_pos _ _).ne'

def calibrated (i : Family) (b ε : ℝ) (d : Localization.Profile) (U : Profile) (z : State)
    (q : Point) := (rayPressure i U q-z p)/(ε*pivot i b d)

theorem mark_eq (i : Family) (b ε : ℝ) (d : Localization.Profile) (U : Profile) (z : State)
    (q : Point) : mark i b ε U z q = ratio i d * calibrated i b ε d U z q := by
  unfold calibrated mark
  rw [pivot_eq,← mul_assoc,← div_div _ _ (ratio i d), mul_div_cancel₀ _ (ratio_pos _ _).ne']

structure Tip (c : PlaneBounds) (i : Family) (b ε a t : ℝ)
    (d : Localization.Profile) (U : Profile) (z : State) : Prop where
  data : ∃ v vel, PlaneRate.Incoming i U (X U i) b a t z v vel ∧
    |v-ε*pivot i b d| ≤ c.C*ε^2

theorem choose_tip (face : PlaneFace i b d c.A c.s c.W c.E 1 c.r c.C ε R U t a x) :
    ∃ z, Tip c i b ε a t d U z := by
  obtain ⟨_,_,_,_,_,z,_,_,_,_,cusp,_,_,inc,_⟩ := face.cusp
  exact ⟨z,⟨⟨_,_,inc,cusp.amplitude⟩⟩⟩

theorem EntranceBand.trace_scale (h : EntranceBand c i b ε w B t a x d R U N)
    (tip : Tip c i b ε a t d U z) :
    |gamma*z p-1| ≤ gamma*(‖coord p‖*(B*ε)) := by
  obtain ⟨_,_,hi,_⟩ := tip.data
  have bound := h.background_trace hi
  rw [show gamma*z p-1 = gamma*(coord p (z-background b)) by
    rw [map_sub,coord_apply,coord_apply,background_p]; unfold gamma; ring,abs_mul,
    abs_of_pos gamma_pos,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (((coord p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))) gamma_pos.le

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.ratio_pos
#print axioms MHDFourCusp.MHD.General.pivot_eq
#print axioms MHDFourCusp.MHD.General.pivot_ne
#print axioms MHDFourCusp.MHD.General.mark_eq
#print axioms MHDFourCusp.MHD.General.choose_tip
#print axioms MHDFourCusp.MHD.General.EntranceBand.trace_scale
