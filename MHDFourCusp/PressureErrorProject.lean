import MHDFourCusp.PressureLeibniz

/-! Linear operations on the commuted error, before bounding it. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {q : Point → E} {x : Point}

theorem error_jet_minus_main {A : E → Grad E →L[ℝ] F} {f : E → F}
    (hq : ContDiffAt ℝ ∞ q x) (hA : ContDiffAt ℝ ∞ A (q x)) (α : Word) :
    error α A f q x = jet α (f ∘ q) x -
      jet α (fun z => A (q z) (gradient q z)) x +
      A (q x) (gradient (jet α q) x) := by
  have hh := leibniz (hA.comp x hq) (gradient_smooth hq) α
  rw [separate, commute_gradient hq α] at hh
  change jet α (fun z => A (q z) (gradient q z)) x =
    A (q x) (gradient (jet α q) x) + terms 1 α (A ∘ q) (gradient q) x at hh
  rw [error, hh]
  abel

theorem error_project {A : E → Grad E →L[ℝ] F} {f : E → F}
    (hq : ContDiffAt ℝ ∞ q x) (hA : ContDiffAt ℝ ∞ A (q x))
    (hf : ContDiffAt ℝ ∞ f (q x)) (L : F →L[ℝ] G) (α : Word) :
    L (error α A f q x) = error α (fun z => L.comp (A z)) (L ∘ f) q x := by
  have hA' : ContDiffAt ℝ ∞ (fun z => L.comp (A z)) (q x) :=
    contDiffAt_const.clm_comp hA
  rw [error_jet_minus_main hq hA, error_jet_minus_main hq hA', map_add, map_sub]
  change L (jet α (f ∘ q) x) - L (jet α (fun z => A (q z) (gradient q z)) x) +
      L (A (q x) (gradient (jet α q) x)) =
    jet α (fun z => L ((f ∘ q) z)) x -
      jet α (fun z => L ((A ∘ q) z (gradient q z))) x +
      L (A (q x) (gradient (jet α q) x))
  rw [jet_linear (hf.comp x hq) L α,
    jet_linear ((hA.comp x hq).clm_apply (gradient_smooth hq)) L α]
  rfl

end MHDFourCusp.MHD.PressureWord

#print axioms MHDFourCusp.MHD.PressureWord.error_jet_minus_main
#print axioms MHDFourCusp.MHD.PressureWord.error_project
