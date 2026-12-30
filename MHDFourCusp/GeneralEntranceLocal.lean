import MHDFourCusp.GeneralEntranceNeighborhood
import MHDFourCusp.GeneralEntranceUniformWords

/-!
# Uniform estimates over a neighborhood of a field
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
local notation (name := entryLocal) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen Slopes)
variable {e : Eigen} {u : State} {r : ℝ}

theorem fit_window (c : PlaneBounds) (i : Family) (B : ℝ) (N : ℕ) (hJ : 1 < J)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      ∀ v : State, dist (background s.b) v ≤ r/2 → s.Both (radiusSet v r) := by
  have hv : SmoothJetBound target 0 (fun (s : Sample c i B J N k n) y =>
      s.ε⁻¹ • (s.resolved y - background s.b)) :=
    resolved_centered (by omega) (by omega) (by omega) hJ hk
  have hw : SmoothJetBound target 0 (fun (s : Sample c i B J N k n) y =>
      s.ε⁻¹ • (fun j => s.cross j y : Slopes)) := by
    simpa only [pow_one] using scaled_slopes (c := c) (i := i) (B := B)
      (a := 1) (j := 0) (N := N) (by omega) (by omega) hn hJ hk
  obtain ⟨A,_,ha⟩ := hv.2 [] le_rfl
  obtain ⟨D,_,hd⟩ := hw.2 [] le_rfl
  filter_upwards [eventually_small (max B (max A D)) (half_pos hr)] with ε small
  rintro s rfl v hb
  exact s.fit (le_max_left _ _) ((ha s).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((hd s).trans ((le_max_right _ _).trans (le_max_right _ _))) hb small

/-- The constant for all derivatives is chosen before the amplitude and
the particular nearby background. No hypothesis on the pressure graph
or on its derivatives occurs among the sample conditions. -/
theorem Window.estimates (w : Window i e u r) (c : PlaneBounds) (B : ℝ) {j : ℕ}
    (hJ : 1 < J) (hk : j+1 ≤ k) (hN : j ≤ N) (h₂ : 2 ≤ k) (hn : 51*(j+1)+3 ≤ n) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      dist (background s.b) u ≤ r/2 →
      s.Both (radiusSet u r) ∧ ∀ α : Word, α.length ≤ j →
        ‖PressureWord.jet α (s.packed e) s.target‖ ≤ C ∧ ‖PressureWord.jet α (s.chart e).V s.target‖ ≤ C*ε^3 := by
  obtain ⟨A,hA,ha⟩ := uniform_normalized c B hk hN hn hJ h₂ w.toBranchOn
  let T := {s : Sample c i B J N k n // s.Both (radiusSet u r)}
  have term := V_cubic hk hN hn hJ h₂ w.toBranchOn
    (σ := fun s : T => s.val) (fun s => s.property)
  obtain ⟨D,_,hd⟩ := physical_scale (f := fun s : T => (s.val.chart e).V)
    (fun s => pow_pos s.val.pos 3) term
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [fit_window c i B N hJ h₂ (show 2 ≤ n by omega) w.pos] with ε ok
  rintro s rfl hb
  have both := ok s rfl u hb
  refine ⟨both,fun α hα => ⟨(ha s both α hα).trans (le_max_left _ _),?_⟩⟩
  exact (hd ⟨s,both⟩ α hα).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos s.pos 3).le)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.fit_window
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.estimates
