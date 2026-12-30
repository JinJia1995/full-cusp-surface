import MHDFourCusp.PressureLeibniz

/-!
# The first derivatives on a tilted cut

For a word of length one the term in which every derivative hits the
operator is already the entire commutator. Including the singletons
again would count this term twice. We only use the equation as a germ
near the point of evaluation.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem clock_first_source (Q : Point → E) (A : Point → Grad E →L[ℝ] F)
    (source : Point → F) (x : Point) (α : Word)
    (hq : ContDiffAt ℝ ∞ Q x) (hA : ContDiffAt ℝ ∞ A x)
    (he : (fun z => A z (gradient Q z)) =ᶠ[𝓝 x] source)
    (hα : α.length = 1) :
    A x (gradient (jet α Q) x) =
      jet α source x - jet α A x (gradient Q x) := by
  have hzero : interior 1 α A (gradient Q) x = 0 := by
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hα
    simp [interior, Commutator.splits]
  have h := leibniz hA (gradient_smooth hq) α
  rw [separate, commute_gradient hq α, endpoint (le_of_eq hα.symm), hzero, add_zero] at h
  exact eq_sub_of_add_eq (h.symm.trans (jet_congr he α).self_of_nhds)

end MHDFourCusp.MHD.PressureWord
