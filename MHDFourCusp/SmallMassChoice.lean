import MHDFourCusp.SmallMass
import MHDFourCusp.SmallMassRange

/-!
# Choosing one comparison constant before the amplitude

At ε = 1 the pressure eigenvector and label are exactly the original
pair. A compact test there suffices for all positive amplitudes at
most one. The same constant also applies to every admissible
multiplier and to every order.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open SmallCoefficient (Low)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)

variable {i : Family} {κ H E J ε D c₀ : ℝ} {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}

open Hierarchy (energy)

/-- On a regular prefix the normal matrix estimate can already supply
the normalized range. In that case only the size of that range is
needed to choose the comparison constant. -/
theorem Radius.compare_normalized (hr : Radius i κ H) (R : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}
      {ν δ c L E D c₀ ε : ℝ}, 0 < ε → ε ≤ 1 → q.e = branch i ε →
      Top.Tube b q cut rest κ E D c₀ → Bounds b q cut ν δ c L →
      b.On (fun z => normalized ε (state q z) ∈ rangeSet κ R) →
      ∀ N t, t ∈ Icc b.start b.stop →
      Compare C (energy b q cut ν N t) (SmallDensity.direct ε b q N t) ∧
      SmallDensity.direct ε b q N t ≤ Hierarchy.direct b q N t ∧
      ε^2 * Hierarchy.direct b q N t ≤ SmallDensity.direct ε b q N t := by
  obtain ⟨M,L,g⟩ := (hr.region (show 0 < (1:ℝ) from zero_lt_one) R).2.2
  have one : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [one] at g
  refine ⟨Hierarchy.constant M L,SmallDensity.constant_one g,?_⟩
  intro b q cut ν δ c L₀ E D c₀ ε he hu hf h a hk N t ht
  exact ⟨SmallDensity.compare h a he hf g hk N ht,
    SmallDensity.direct_bounds h he hu N ht⟩

/-- The upper and lower conversion costs have different powers.
In applications the upper bound initializes a regular continuation.
The lower bound returns its estimate to the original coordinates. -/
theorem Radius.scaled_compare (hr : Radius i κ H) (E J : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}
      {ν δ c L D c₀ ε : ℝ}, 0 < ε → ε ≤ 1 → q.e = branch i ε →
      Top.Tube b q cut rest κ E D c₀ → Bounds b q cut ν δ c L →
      b.On (fun z => Low q z ε J) → ∀ N t, t ∈ Icc b.start b.stop →
      Compare C (energy b q cut ν N t) (SmallDensity.direct ε b q N t) ∧
      SmallDensity.direct ε b q N t ≤ Hierarchy.direct b q N t ∧
      ε^2 * Hierarchy.direct b q N t ≤ SmallDensity.direct ε b q N t := by
  obtain ⟨C,hC,hcmp⟩ := hr.compare_normalized (max E J)
  refine ⟨C,hC,?_⟩
  intro b q cut ν δ c L D c₀ ε he hu hf h a hj
  exact hcmp he hu hf h a (normalized_range he hu h hj)

end MHDFourCusp.Terminal.EntranceCell
end
