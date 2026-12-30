import MHDFourCusp.GeneralFormationStatement

/-!
# Separation in physical spacetime and both transverse periods
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional
open CartesianEnergy FullBoundary
open FullCover (Angles)
open FullAtlas (event)
open MHDFourCusp.Cauchy (SurfaceData Admissible Height TorusPeriodic under face contacts)
open PressureRows (db)
open CartesianEnergy.Sobolev (normTen)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ : ℝ}
    {τ x : Family → ℝ} {T X : SurfaceData} {R : Height} {i : Family}

theorem Located.periodic {τ x : ℝ} {T X : Angles → ℝ} (h : Located ε τ x T X) :
    TorusPeriodic X := by
  intro j z
  have eq : (Pi.single j (2*Real.pi) : Angles) =
      (2*Real.pi) • (Pi.single j 1 : Angles) := by
    funext a
    by_cases e : a = j <;> simp [Pi.single_apply,e]
  rw [eq]
  exact h.turn j z

theorem separate_angles (gap : Gap d.W τ x) (small : 2*ε^16 < d.W)
    (a : ∀ i, Located ε (τ i) (x i) (T i) (X i)) (i j : Family)
    (lt : i.index < j.index) (y z : Angles) :
    2*|T i y-T j z| < X j z-X i y := by
  obtain ⟨ti,xi⟩ := (a i).close y
  obtain ⟨tj,xj⟩ := (a j).close z
  have bound : |T i y-T j z| ≤ ε^16+|τ i-τ j|+ε^16 := by
    apply (abs_sub_le _ (τ j) _).trans
    rw [abs_sub_comm (τ j) (T j z)]
    exact add_le_add ((abs_sub_le _ (τ i) _).trans (add_le_add ti le_rfl)) tj
  linarith only [gap i j lt,bound,(abs_le.mp xi).2,(abs_le.mp xj).1,small,d.positive.2.2.1]

theorem small_displacements (d : PlaneBounds) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*ε^16 < d.W := by
  have close : ∀ᶠ ε in 𝓝 (0:ℝ), 2*ε^16 < d.W :=
    (show ContinuousAt (fun e : ℝ => 2*e^16) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using d.positive.2.2.1)
  exact close.filter_mono nhdsWithin_le_nhds

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Located.periodic
#print axioms MHDFourCusp.MHD.General.Comparison.separate_angles
#print axioms MHDFourCusp.MHD.General.Comparison.small_displacements
