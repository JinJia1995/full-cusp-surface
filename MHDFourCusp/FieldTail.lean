import MHDFourCusp.FieldShape
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-sided pressure variation along an affine ray
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MeasureTheory
variable {V : ℝ → ℝ} {q b δ : ℝ}

/-- Total variation to the right of the point of maximal compression. -/
def tail (V : ℝ → ℝ) (q : ℝ) := ∫ x in Ioi q, |deriv V x|

theorem tail_nonneg (V : ℝ → ℝ) (q : ℝ) : 0 ≤ tail V q :=
  integral_nonneg fun _ => abs_nonneg _

theorem Shape.slope_le (h : Shape V q) (y : ℝ) :
    |deriv V y| ≤ strength V q := by
  have e (x) : deriv V q ≤ deriv V x := by
    rcases eq_or_ne x q with rfl|ne
    · exact le_rfl
    exact (h.strict x ne).le
  have l := e (-y)
  rw [h.odd] at l
  unfold strength
  exact abs_le.mpr ⟨by rw [neg_neg]; exact e y, by linarith only [l]⟩

theorem decay {V : ℝ → ℝ} (h : HasCompactSupport V) : Tendsto V atTop (𝓝 0) := by
  have e : V =ᶠ[atTop] fun _ => 0 :=
    (hasCompactSupport_iff_eventuallyEq.mp h).filter_mono
      (atTop_le_cocompact.trans cocompact_le_coclosedCompact)
  exact tendsto_const_nhds.congr' e.symm

theorem Shape.slope_continuous (h : Shape V q) : Continuous (deriv V) :=
  (contDiff_infty_iff_deriv.mp h.smooth).2.continuous

theorem Shape.deriv_integrable (h : Shape V q) :
    Integrable (deriv V) volume :=
  h.slope_continuous.integrable_of_hasCompactSupport h.compact.deriv

theorem Shape.tail_integral (h : Shape V q) :
    (∫ x in Ioi q, deriv V x) = -V q := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := q) (fun x _ => (h.smooth.differentiable (by simp) x).hasDerivAt)
    h.deriv_integrable.integrableOn (decay h.compact)

theorem Shape.tail_eq (h : Shape V q) (hs : ∀ x ∈ Ioi q, deriv V x ≤ 0) :
    tail V q = V q := by
  have e : EqOn (fun x => |deriv V x|) (fun x => -deriv V x) (Ioi q) :=
    fun _ hx => abs_of_nonpos (hs _ hx)
  rw [tail,setIntegral_congr_fun measurableSet_Ioi e,integral_neg,h.tail_integral,neg_neg]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.tail_nonneg
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.slope_le
#print axioms MHDFourCusp.MHD.General.SingleBump.decay
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.slope_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.deriv_integrable
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.tail_integral
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.tail_eq
