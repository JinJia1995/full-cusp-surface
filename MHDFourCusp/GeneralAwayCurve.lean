import MHDFourCusp.GeneralReserveRay
import MHDFourCusp.GeneralEntranceDistance

/-!
# Quadratic spacing controls the distance from the actual minimizing label
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneFlow (Below Point)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w u y : ℝ} {φ : ℝ → State}
    {R G : ℝ → ℝ} {U : Profile} {a t x : Family → ℝ}
    {d : Family → Localization.Profile} {i : Family}

theorem PlaneResult.small_label (p : PlaneResult b φ ε ρ c d t a x l R G U)
    (he : 0 < ε) (hu : u < t i) (hs : |u-(d i).time ε| ≤ 1)
    (hy : y ∈ Icc ((d i).a₀-c.r) ((d i).a₀+c.r))
    (hk : ε^2 ≤ (d i).curvature/4) (tiny : spacing (X U i) (u,y) < ε^18) :
    |y-a i| ≤ ε^8 := by
  obtain ⟨J,_,_,_,_,_,_,past,_,reg,cusp,_⟩ := (p.actual.face i).cusp
  have time := (cusp.temporal reg ⟨by linarith only [(abs_le.mp hs).1],hu.le⟩ hy).1
  have low := (cusp.spatial reg hy).1
  rw [past.spacing u hu] at time
  have pos := mul_nonneg (half_pos (mul_pos he (d i).k_pos)).le (sub_nonneg.mpr hu.le)
  change ε*(d i).k/2*(t i-u) ≤ spacing (X U i) (u,y) - J (t i) y at time
  have hsq : ε^2 * |y-a i|^2 ≤ ε^2 * (ε^8)^2 := by
    rw [sq_abs,show ε^2 * (ε^8)^2 = ε^18 by ring]
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans
      (low.trans (by linarith only [time,pos,tiny]))
  exact (sq_le_sq₀ (abs_nonneg _) (pow_pos he _).le).mp
    (le_of_mul_le_mul_left hsq (sq_pos_of_pos he))

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneResult.small_label
