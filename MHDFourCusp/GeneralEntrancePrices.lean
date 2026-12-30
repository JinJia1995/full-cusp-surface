import MHDFourCusp.GeneralEntrancePivot

/-!
# Uniform distortion bounds for the calibrated pressure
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


theorem divide_charge {a x D : ℝ} (he : 0 < ε) (price : |a| ≤ ε*D)
    (hJ : |x⁻¹| ≤ J) : |a/(ε*x)| ≤ D*J := by
  rw [← div_div,div_eq_mul_inv _ x,abs_mul,abs_div,abs_of_pos he]
  exact mul_le_mul ((div_le_iff₀ he).mpr (by rwa [mul_comm])) hJ (abs_nonneg _)
    (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans price) he)

theorem EntranceBand.center_price (h : EntranceBand c i b ε w B t a x d R U N)
    (bg : Background R U b c.K) (hN : 1 ≤ N) (tip : Tip c i b ε a t d U z)
    (hJ : |(pivot i b d)⁻¹| ≤ J) (hu : u ∈ Ico (t-w) t) :
    |calibrated i b ε d U z (u,a)| ≤ B*ε^2*(t-u)*J := by
  obtain ⟨_,_,inc,_⟩ := tip.data
  have hw := (pow_pos h.amplitude 50).trans h.reach
  have step := (h.read_pressure bg hN inc hu (show |a-a| ≤ w by simpa using hw.le)).1
  apply divide_charge h.amplitude _ hJ
  apply step.trans_eq
  rw [sub_self,abs_zero]
  ring

theorem EntranceBand.slope_price (h : EntranceBand c i b ε w B t a x d R U N)
    (bg : Background R U b c.K) (hb : b ∈ fields) (hN : 1 ≤ N)
    (tip : Tip c i b ε a t d U z) (hJ : |(pivot i b d)⁻¹| ≤ J)
    (small : gamma*(‖coord p‖*(B*ε)) ≤ 1)
    (hu : u ∈ Ico (t-w) t) (hy : |y-a| ≤ w) :
    let q := Commuted.L (rayPressure i U) (u,y)
    |q/(ε*pivot i b d)-1| ≤ (B*|y-a|+B*(t-u)+2*c.C*ε)*J + gamma*(‖coord p‖*(B*ε)) := by
  obtain ⟨v,_,inc,hv⟩ := tip.data
  have step := (h.read_pressure bg hN inc hu hy).2
  have hz := h.trace_scale tip
  have hz' : |gamma*z p| ≤ 2 := by
    have e := abs_le.mp (hz.trans small)
    exact abs_le.mpr ⟨by linarith only [e.1],by linarith only [e.2]⟩
  intro q
  apply (abs_sub_le _ (gamma*z p) _).trans
  refine add_le_add ?_ hz
  have nz := mul_ne_zero h.amplitude.ne' (pivot_ne hb i d)
  rw [div_sub' nz]
  apply divide_charge h.amplitude _ hJ
  apply (abs_sub_le _ (v*(gamma*z p)) _).trans
  rw [← sub_mul,abs_mul]
  exact (add_le_add step (mul_le_mul hv hz' (abs_nonneg _) ((abs_nonneg _).trans hv))).trans_eq
    (by ring)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.divide_charge
#print axioms MHDFourCusp.MHD.General.EntranceBand.center_price
#print axioms MHDFourCusp.MHD.General.EntranceBand.slope_price
