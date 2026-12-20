import SobolevDensity
import CylinderTrace
import PeriodicBox
import WeakSymmetry
import SupportIntegral

/-!
# The Sobolev norm on the prescribed period cell

Translate each transverse interval to start at zero. The weak derivatives
have the original periods. Then remove the longitudinal parts outside
the prescribed support, where all these derivatives vanish almost everywhere.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J J' : List (Fin (n+1)) → Point n → E}

def supportCell (period : Fin n → ℝ) (P D₀ : ℝ) : Set (Point n) :=
  Icc (Fin.cases (P-D₀) (fun _ => 0)) (Fin.cases (P+D₀) period)

theorem WeakPerturbation.cylinder_mass (data : WeakPerturbation N period P D₀ J)
    (hp : ∀ j, 0 < period j) (a b : Point n)
    (width : ∀ j : Fin n, b j.succ - a j.succ = period j)
    (left : a 0 < P-D₀) (right : P+D₀ < b 0) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    (∑ β ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖data.rows a b f hf β - Reg.smoothJet e a b (SimpleWave.Axes.origin e none)
        (spatial n) 0 (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) β‖^2) =
      ∑ α ∈ StripNorm.words (Fin (n+1)) (N+1), ∫ x in supportCell period P D₀, ‖J α x‖^2 := by
  rw [data.mass_identity]
  refine Finset.sum_congr rfl fun α mem => ?_
  have hα := StripNorm.mem_words.mp mem
  have loc := (local_square_integrable (J α) (data.square α hα)).2
  refine (transverse_integral hp a b width (fun x => ‖J α x‖^2) loc ?_).trans
    (data.support_integral α hα _ _ left right)
  intro j
  filter_upwards [data.periodic_derivative α hα j] with x hx
  exact congrArg (fun z : E => ‖z‖^2) hx

end
end Cusp.Cartesian
