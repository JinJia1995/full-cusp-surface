import MHDFourCusp.GeneralEntranceOrdinary

/-!
# The centered state and tilt rows of the first derivative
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
local notation (name := entryPrincipal) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Slopes Eigen HasD)
open PressureWord (gradient)

def offset (s : Sample c i B J N k n) (y : Point) : Args := s.tiltedArgs y - (background s.b,0)

theorem offset_control (c : PlaneBounds) (i : Family) (B : ℝ) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 2 ≤ n) :
    ∃ C ≥ (0:ℝ), ∀ s : Sample c i B J N k n,
      dist (s.tiltedArgs s.target) (background s.b,0) ≤ C*s.ε ∧
      ∀ v : Index, ‖step v s.offset s.target‖ ≤ C*s.ε := by
  have u : SmoothJetBound target 1 (fun (s : Sample c i B J N k n) y =>
      s.ε⁻¹ • (s.resolved y - background s.b)) :=
    resolved_centered (by omega) (by omega) (by omega) hJ hk
  have a : SmoothJetBound target 1 (fun (s : Sample c i B J N k n) y =>
      s.ε⁻¹ • (fun j => s.cross j y : Slopes)) := by
    simpa only [pow_one] using scaled_slopes (c := c) (i := i) (B := B)
      (a := 1) (j := 1) hk hN hn hJ hk
  have b : SmoothJetBound target 1 (fun (s : Sample c i B J N k n) y => s.ε⁻¹ • s.offset y) := by
    simpa only [offset,tiltedArgs,Prod.mk_sub_mk,sub_zero,Prod.smul_mk] using u.prod a
  obtain ⟨C,hC,h⟩ := physical_scale (f := offset) pos b
  exact ⟨C,hC,fun s => ⟨by rw [dist_eq_norm]; exact h s [] (by decide),fun v => h s [v] le_rfl⟩⟩

theorem offset_step (s : Sample c i B J N k n) {e : Eigen}
    (h : ContDiffAt ℝ ∞ (PressureWord.state (s.chart e)) s.target) (v : Index) :
    let d := PressureWord.gradient (PressureWord.state (s.chart e)) s.target v
    step v s.offset s.target = (d.1,d.2.1.2) := by
  let L : PressureWord.Q →L[ℝ] Args := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hh := (HasD.eval (h.differentiableAt (by simp)) (Cartesian.e v)).linear L
  exact ((hh.sub (HasD.const _ _ (background s.b,0))).change (sub_zero _)).value

theorem spacing_step (s : Sample c i B J N k n) {e : Eigen}
    (h : ContDiffAt ℝ ∞ (PressureWord.state (s.chart e)) s.target) (v : Index) :
    (PressureWord.gradient (PressureWord.state (s.chart e)) s.target v).2.1.1 =
        step v s.thickness s.target := by
  let L : PressureWord.Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  exact (jet_linear h L [v]).symm

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.offset_control
#print axioms MHDFourCusp.MHD.General.Entry.Sample.offset_step
#print axioms MHDFourCusp.MHD.General.Entry.Sample.spacing_step
