import MHDFourCusp.PressureLeibniz

/-! Constant linear combinations commute with the actual split lists. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Commutator
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Point}

theorem jet_const_scalar {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {f : Point → J} (hf : ContDiffAt ℝ ∞ f x) (r : ℝ) (α : Word) :
    jet α (fun z => r • f z) x = r • jet α f x :=
  jet_linear hf (r • ContinuousLinearMap.id ℝ J) α

theorem terms_add_operator {A B : Point → E →L[ℝ] F} {Y : Point → E}
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) (k : ℕ) (α : Word) :
    terms k α (fun z => A z + B z) Y x = terms k α A Y x + terms k α B Y x := by
  unfold terms
  generalize splits k α = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [jet_add hA hB, ContinuousLinearMap.add_apply, ih]
    abel

theorem terms_smul_operator {A : Point → E →L[ℝ] F} {Y : Point → E}
    (hA : ContDiffAt ℝ ∞ A x) (r : ℝ) (k : ℕ) (α : Word) :
    terms k α (fun z => r • A z) Y x = r • terms k α A Y x := by
  unfold terms
  generalize splits k α = l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [jet_const_scalar hA, ContinuousLinearMap.smul_apply, ih, smul_add]

variable {q : Point → E}
  {A B : E → Grad E →L[ℝ] F} {f g : E → F}

theorem error_add_operator (hA : ContDiffAt ℝ ∞ (A ∘ q) x)
    (hB : ContDiffAt ℝ ∞ (B ∘ q) x)
    (hf : ContDiffAt ℝ ∞ (f ∘ q) x) (hg : ContDiffAt ℝ ∞ (g ∘ q) x) (α : Word) :
    error α (fun z => A z + B z) (fun z => f z + g z) q x =
      error α A f q x + error α B g q x := by
  unfold error
  change jet α (fun y => (f ∘ q) y + (g ∘ q) y) x -
      terms 1 α (fun y => (A ∘ q) y + (B ∘ q) y) (gradient q) x = _
  rw [jet_add hf hg, terms_add_operator hA hB]
  abel

theorem error_smul_operator (hA : ContDiffAt ℝ ∞ (A ∘ q) x)
    (hf : ContDiffAt ℝ ∞ (f ∘ q) x) (r : ℝ) (α : Word) :
    error α (fun z => r • A z) (fun z => r • f z) q x = r • error α A f q x := by
  unfold error
  change jet α (fun y => r • (f ∘ q) y) x -
      terms 1 α (fun y => r • (A ∘ q) y) (gradient q) x = _
  rw [jet_const_scalar hf, terms_smul_operator hA, smul_sub]

theorem error_no_forcing (α : Word) :
    error α A (fun _ => (0 : F)) q x = -terms 1 α (A ∘ q) (gradient q) x := by
  unfold error
  change jet α (fun _ => (0:F)) x - _ = _
  rw [jet_zero, zero_sub]

end MHDFourCusp.MHD.PressureWord

#print axioms MHDFourCusp.MHD.PressureWord.error_add_operator
#print axioms MHDFourCusp.MHD.PressureWord.error_smul_operator
