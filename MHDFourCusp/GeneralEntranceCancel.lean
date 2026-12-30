import MHDFourCusp.GeneralEntranceWeak

/-!
# Cancellation of the principal column in the physical graph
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
local notation (name := entryCancel) "Σ₁" => Sample c i B J N k n

open Pressure (project)
def principalScale (s : Σ₁) := s.ε * gauge i s.b
def oldFlat (s : Σ₁) := s.flat ∘ s.returnMap
def oldMinor (s : Σ₁) := s.minor ∘ s.returnMap
def defect (s : Σ₁) (x : Point) :=
  project (coord p) (s.flat x) (step normalIndex s.observed x - step normalIndex s.basic x)
def remainder (s : Σ₁) :=
  (fun x => (s.divisor x)⁻¹ • s.defect x) ∘ s.returnMap

theorem principal_ne (s : Σ₁) : s.principalScale ≠ 0 :=
  mul_ne_zero s.pos.ne' (gauge_ne i s.ready.inlet.hb)

theorem divisor_near (s : Σ₁) : ∀ᶠ x in 𝓝 s.raw, 0 < s.divisor x :=
  (PressureWord.step_smooth s.smooth_signal normalIndex).continuousAt.eventually
    (lt_mem_nhds s.divisor_pos)

theorem split_actual (s : Σ₁) :
    ∀ᶠ x in 𝓝 s.raw, step normalIndex s.observed x =
      (s.divisor x * s.principalScale) • s.flat x + s.gap x • s.minor x + s.defect x := by
  filter_upwards [s.split_wave,s.read_derivative normalIndex] with x h hr
  have eq : s.divisor x * s.principalScale = coord p (step normalIndex s.observed x) := by
    rw [divisor,hr]
    change s.principalScale⁻¹ * _ * s.principalScale = _
    rw [mul_right_comm,inv_mul_cancel₀ s.principal_ne,one_mul]
    rfl
  rw [eq,defect,Pressure.project_apply,map_sub,sub_smul]
  have e : s.gap x • s.minor x = step normalIndex s.basic x -
      coord p (step normalIndex s.basic x) • s.flat x := (sub_eq_of_eq_add' h).symm
  rw [e]
  abel

theorem resolved_derivative (s : Σ₁) (hk : 2 ≤ k) :
    step normalIndex s.resolved =ᶠ[𝓝 s.target]
      (fun x => (s.divisor x)⁻¹ • step normalIndex s.observed x) ∘ s.returnMap :=
  (jet_congr (s.resolved_eq hk) [normalIndex]).trans (s.returning_label s.observed_smooth)

/-- The plane wave has disappeared from the difference before the division.
Only the projected weak waves are multiplied by the true spacing. -/
theorem cancel (s : Σ₁) (hk : 2 ≤ k) :
    ∀ᶠ y in 𝓝 s.target, step normalIndex s.resolved y =
      s.principalScale • s.oldFlat y + s.thickness y • s.oldMinor y + s.remainder y := by
  filter_upwards [s.resolved_derivative hk,s.density_eq hk,s.returning s.split_actual,
    s.returning s.divisor_near] with y h he split pos
  simp only [h,he,Function.comp_apply,split,smul_add,smul_smul,
    inv_mul_cancel_left₀ pos.ne',oldFlat,oldMinor,remainder,density]

theorem defect_scaled {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) x => (s.ε^a)⁻¹ • s.defect x) := by
  have h := delta_derivative (c := c) (i := i) (B := B) (J := J) hk hN ha normalIndex
  apply (h.sub ((h.linear (coord p)).smul (shorter flat_words (by omega)))).germ
  intro s
  filter_upwards with x
  rw [defect,map_smul,Pressure.project_apply,smul_sub,smul_smul]
  rfl

theorem remainder_scaled {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a ≤ n)
    (hn : 1 ≤ n) (hJ : 1 < J) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^a)⁻¹ • s.remainder y) := by
  have h := (divisor_inv (c := c) (i := i) (B := B) hk hN hn hJ).smul
    (defect_scaled hk hN ha)
  apply (transfer (by omega) (by omega) hn hJ (by omega) h).germ
  intro s
  filter_upwards with y
  exact smul_comm _ _ _

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.principal_ne
#print axioms MHDFourCusp.MHD.General.Entry.Sample.divisor_near
#print axioms MHDFourCusp.MHD.General.Entry.Sample.split_actual
#print axioms MHDFourCusp.MHD.General.Entry.Sample.resolved_derivative
#print axioms MHDFourCusp.MHD.General.Entry.Sample.cancel
#print axioms MHDFourCusp.MHD.General.Entry.Sample.defect_scaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.remainder_scaled
