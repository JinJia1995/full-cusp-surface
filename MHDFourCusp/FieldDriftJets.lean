import MHDFourCusp.FieldShiftJets
import MHDFourCusp.FieldDisplacement

/-!
# The field correction and all of its derivatives on the common coordinate
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {f : ℝ → ℝ}

theorem inverse_factor (hf : ContDiff ℝ ∞ f) (hb : ∀ x, f x ∈ fields) :
    ContDiff ℝ ∞ (fun x => denominator (f x) / factor (f x)) := by
  have h₁ : ContDiff ℝ ∞ (fun x => Hf (f x)) := by
    simpa only [weight_fast _ (rfl : Family.rightFast.branch = 1)] using
      weight_parameter hf hb .rightFast
  have h₂ : ContDiff ℝ ∞ (fun x => Hs (f x)) := by
    simpa only [weight_slow _ (rfl : Family.rightSlow.branch = -1)] using
      weight_parameter hf hb .rightSlow
  have ht : ContDiff ℝ ∞ (fun x => Real.sqrt (f x^4+4)) :=
    ((hf.pow 4).add contDiff_const).sqrt (fun x => by positivity)
  have hg : ContDiff ℝ ∞ factor := by unfold factor; fun_prop
  exact ((((contDiff_const.mul (ht.pow 3)).mul h₁).mul h₂).mul (h₁.add h₂)).div
    (hg.comp hf) (fun x => (lt_of_lt_of_le (by norm_num) (factor_lower (hb x))).ne')

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {q : I → ℝ}
    {D : ℝ}
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0)
include h hj hs

theorem displacement_jets (hf : ContDiff ℝ ∞ f) (hb : ∀ x, f x ∈ fields) :
    LabelJets (fun s x => displacement (V s) (q s) (f x)) := by
  have fast := shift_jets h hj hs hf hb .rightFast
  have slow := shift_jets h hj hs hf hb .rightSlow
  have eq (s : I) (x : ℝ) :
      displacement (V s) (q s) (f x) =
      -(shift (f x) (V s) (q s) .rightFast + -shift (f x) (V s) (q s) .rightSlow) *
        (strength (V s) (q s) * (denominator (f x)/factor (f x))) := by
    rw [displacement,sigma,coefficient,sub_eq_add_neg,div_div_eq_mul_div]
    ring
  simp_rw [eq]
  exact (fast.add slow.neg).neg.mul
    ((LabelJets.const (strength_continuous h hj hs)).mul (fixed (inverse_factor hf hb)))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.inverse_factor
#print axioms MHDFourCusp.MHD.General.SingleBump.displacement_jets
