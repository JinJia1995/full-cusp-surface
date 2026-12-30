import MHDFourCusp.GeneralEntranceVelocity
import MHDFourCusp.GeneralConvex

/-!
# The leading compression term at the physical pressure label
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryCompression) "Σ₁" => Sample c i B J N k n

theorem derivative_error {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^2)⁻¹ •
      (step normalIndex s.baseAt y - s.principalScale • s.oldFlat y)) := by
  have ha : SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^2)⁻¹ • s.oldMinor y) :=
    lower_power pos unit (by decide : 2 ≤ 3)
      (weak_return hk hN (by omega) hJ)
  have hb : SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^2)⁻¹ • s.remainder y) :=
    remainder_scaled hk hN (by omega) (by omega) hJ
  have hc : SmoothJetBound target (j+1) (fun (s : Σ₁) y =>
      (s.ε^2)⁻¹ • (s.resolved y - s.baseAt y)) :=
    pulled_error hk (by omega) (by omega) (by omega) hJ h₂
  have hd := diff_factor hc (resolved_words hk (by omega) (by omega) hJ h₂).1
    baseAt_smooth normalIndex
  apply ((((thickness_words hk hN (by omega) hJ h₂).smul ha).add hb).sub hd).germ
  intro s
  filter_upwards [s.cancel h₂] with y hy
  rw [hy, smul_comm (s.thickness y),← smul_add,← smul_sub]
  congr 1
  abel

def waveRate (i : Family) (u : State) :=
  fderiv ℝ (eigenvalue i) u (Pressure.normalized i u (coord p))

theorem waveRate_smooth (i : Family) (u : State) (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (waveRate i) u :=
  ((eigenvalue_smooth i hu).fderiv_right (m := ∞) (by simp)).clm_apply
    (Pressure.normalized_smooth hu (nonzero hu.1))

theorem waveRate_background (i : Family) {b : ℝ} (hb : b ∈ fields) :
    gauge i b * waveRate i (background b) = -i.k := by
  have h : Pressure.normalized i (background b) (coord p) = column i (background b) := by
    have p₁ : coord p (column i (background b)) = 1 := by
      change gamma * background b p = 1
      rw [background_p]; norm_num [gamma]
    rw [Pressure.normalized,p₁,inv_one,one_smul]
  rw [waveRate,h,gauge]
  exact div_mul_cancel₀ _ (genuine_ne i (background_oblique hb))

theorem compression_identity (s : Σ₁) (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) (hJ : 1 < J) :
    step none s.thickness s.target + s.ε*i.k =
    fderiv ℝ (eigenvalue i) (s.baseAt s.target)
      (step normalIndex s.baseAt s.target - s.principalScale • s.oldFlat s.target) -
    step normalIndex s.slip s.target +
    s.principalScale * (waveRate i (s.baseAt s.target) - waveRate i (background s.b)) := by
  rw [s.thickness_time hk hN hn hJ,map_sub,map_smul,smul_eq_mul]
  have h : fderiv ℝ (eigenvalue i) (s.baseAt s.target) (s.oldFlat s.target) =
    waveRate i (s.baseAt s.target) := rfl
  rw [h,principalScale,mul_sub,mul_assoc _ _ (waveRate i (background s.b)),
    waveRate_background i s.ready.inlet.hb]
  ring

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.derivative_error
#print axioms MHDFourCusp.MHD.General.Entry.Sample.waveRate_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.waveRate_background
#print axioms MHDFourCusp.MHD.General.Entry.Sample.compression_identity
