import MHDFourCusp.GeneralEntranceSample
import MHDFourCusp.GeneralEntranceAlgebra

/-!
# Mixed derivative bounds in the original ray coordinates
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
local notation (name := entryRaw) "Σ₁" => Sample c i B J N k n

/-- Applying one of the uniform mixed estimates after adding two
dummy transverse variables never costs a further derivative. -/
theorem row_bound (row : Mixed.Row) (hs : ∀ s : Σ₁,
    Mixed.Local (Mixed.Row.obs i s.U s.ray row) (s.u,s.a₀)) :
    SmoothJetBound raw N (fun (s : Σ₁) y =>
      (row.scale 3 s.ε)⁻¹ * Mixed.Row.obs i s.U s.ray row (planeProj y)) := by
  have pos (s : Σ₁) : 0 < row.scale 3 s.ε := by
    have := s.pos
    cases row <;> simp only [Mixed.Row.scale] <;> positivity
  refine scaled_lift (B := max B 0) (le_max_right _ _) pos ?_ ?_
  · intro s; rw [s.proj]; exact hs s
  · intro s l m h; rw [s.proj]
    exact (s.mix row l m h).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (pos s).le)

theorem spacing_words :
    SmoothJetBound raw N (fun (s : Σ₁) y => spacing s.ray (planeProj y)) := by
  have h := row_bound (c := c) (i := i) (B := B) (J := J) (N := N) (k := k) (n := n)
    .spacing (fun s => s.smooth_ray.deriv _)
  simpa only [Mixed.Row.obs,Mixed.Row.scale,inv_one,one_mul] using h

theorem spacing_time_words :
    SmoothJetBound raw N (fun (s : Σ₁) y =>
      s.ε⁻¹ * Mixed.time (spacing s.ray) (planeProj y)) :=
  row_bound .spacingTime (fun s => (s.smooth_ray.deriv _).deriv _)

theorem amplitude_words :
    SmoothJetBound raw N (fun (s : Σ₁) y => s.ε⁻¹ * amplitude i s.U s.ray (planeProj y)) :=
  row_bound .amplitude (fun s => s.smooth_amplitude)

theorem weak_words (j : Family) :
    SmoothJetBound raw N (fun (s : Σ₁) y =>
      (s.ε^3)⁻¹ * weak i s.U s.ray j (planeProj y)) :=
  row_bound (.weak j) (fun s => s.smooth_weak j)

theorem state_label_words (l : Slot) :
    SmoothJetBound raw N (fun (s : Σ₁) y =>
      s.ε⁻¹ * Commuted.L (fun q => s.state q l) (planeProj y)) :=
  row_bound (.stateLabel l) (fun s => (s.smooth_state l).deriv _)

theorem state_time_words (l : Slot) :
    SmoothJetBound raw N (fun (s : Σ₁) y =>
      (s.ε^3)⁻¹ * Mixed.time (fun q => s.state q l) (planeProj y)) :=
  row_bound (.stateTime l) (fun s => (s.smooth_state l).deriv _)

theorem state_mem (s : Σ₁) : s.state (planeProj s.raw) ∈ c.K := by
  rw [s.proj]
  exact s.ready.inlet.bg.states _ s.reached.below

theorem pow_words (m : ℕ) (j : ℕ) :
    SmoothJetBound raw m (fun (s : Σ₁) _ => s.ε^j) := by
  refine constant (B := 1) ?_
  intro s
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos s.pos _)]
  exact pow_le_one₀ s.pos.le s.unit

theorem epsilon_words (m : ℕ) : SmoothJetBound raw m (fun (s : Σ₁) _ => s.ε) := by
  simpa only [pow_one] using pow_words (c := c) (i := i) (B := B) (J := J)
    (N := N) (n := n) (k := k) m 1

theorem gauge_words (m : ℕ) :
    SmoothJetBound raw m (fun (s : Σ₁) _ => (gauge i s.b)⁻¹) :=
  constant (B := J) (fun s => by rw [Real.norm_eq_abs]; exact s.ready.inlet.cost.cost)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.row_bound
#print axioms MHDFourCusp.MHD.General.Entry.Sample.spacing_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.spacing_time_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.amplitude_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.weak_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.state_label_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.state_time_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.state_mem
#print axioms MHDFourCusp.MHD.General.Entry.Sample.pow_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.epsilon_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.gauge_words
