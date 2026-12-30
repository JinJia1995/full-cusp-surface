import MHDFourCusp.CollarJetAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Recovery of Cartesian trace derivatives at a fixed graph clock.
Only the longitudinal spatial coordinate is changed. On a positive-spacing
core, each Cartesian differentiation consumes one pulled spatial word. -/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Filter Set
open scoped ContDiff Topology

namespace CoreTrace

private abbrev e (i : Fin 3) : Point := Cartesian.e (some i)
private abbrev proj : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (some (0 : Fin 3))

/-- Keep graph time and transverse labels and replace the normal label by
its physical position. Both the input and output are in the graph clock. -/
def map (X : Point → ℝ) (z : Point) : Point :=
  z + (X z-proj z) • e 0

def J (X : Point → ℝ) := step (some 0) X

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the normal position, and the transverse derivative
at fixed normal position. No native time derivative is used. -/
def recover (X : Point → ℝ) (i : Fin 3) (v : Point → E) (z : Point) : E :=
  let n := (J X z)⁻¹ • step (some 0) v z
  if i = 0 then n else step (some i) v z - step (some i) X z • n

theorem map_smooth {X : Point → ℝ} {z : Point} (hX : ContDiffAt ℝ ∞ X z) :
    ContDiffAt ℝ ∞ (map X) z :=
  contDiffAt_id.add ((hX.sub proj.contDiff.contDiffAt).smul contDiffAt_const)

private theorem map_deriv {X : Point → ℝ} {z : Point} (hX : DifferentiableAt ℝ X z)
    (i : Fin 3) :
    fderiv ℝ (map X) z (e i) = e i + (step (some i) X z - proj (e i)) • e 0 := by
  have h := (hasFDerivAt_id z).add
    ((hX.hasFDerivAt.sub proj.hasFDerivAt).smul_const (e 0))
  change HasFDerivAt (map X) _ z at h
  rw [h.fderiv]
  rfl

theorem recover_step {X : Point → ℝ} {f : Point → E} {z : Point}
    (hX : DifferentiableAt ℝ X z) (hf : DifferentiableAt ℝ f (map X z))
    (hJ : J X z ≠ 0) (i : Fin 3) :
    recover X i (f ∘ map X) z = step (some i) f (map X z) := by
  have hd := (hasFDerivAt_id z).add
    ((hX.hasFDerivAt.sub proj.hasFDerivAt).smul_const (e 0))
  change HasFDerivAt (map X) _ z at hd
  have chain (j : Fin 3) :
      step (some j) (f ∘ map X) z =
        step (some j) f (map X z) +
          (step (some j) X z - proj (e j)) • step (some 0) f (map X z) := by
    change fderiv ℝ (f ∘ map X) z (e j) = _
    rw [(hf.hasFDerivAt.comp z hd).fderiv,ContinuousLinearMap.comp_apply,
      ← hd.fderiv,map_deriv hX,map_add,map_smul]
    rfl
  have e0 : proj (e 0) = 1 := by simp [proj,e,Cartesian.e]
  have hnorm : step (some 0) (f ∘ map X) z =
      J X z • step (some 0) f (map X z) := by
    rw [chain 0,e0,show step (some 0) X z = J X z from rfl,
      sub_smul,one_smul]
    abel
  unfold recover
  simp only [hnorm,smul_smul,inv_mul_cancel₀ hJ,one_smul]
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl]
  · have ei : proj (e i) = 0 := by
      simp [proj,e,Cartesian.e,Pi.single_apply,hi,Ne.symm hi]
    rw [if_neg hi,chain i,ei,sub_zero,add_sub_cancel_right]

theorem recover_germ {X : Point → ℝ} {f : Point → E} {z : Point}
    (hX : ContDiffAt ℝ ∞ X z) (hf : ContDiffAt ℝ ∞ f (map X z))
    (hJ : 0 < J X z) (i : Fin 3) :
    recover X i (f ∘ map X) =ᶠ[𝓝 z] (step (some i) f) ∘ map X := by
  have hX' := Cusp.Entry.diff_near hX
  have hf' := (map_smooth hX).continuousAt.tendsto.eventually (Cusp.Entry.diff_near hf)
  have jp : ContinuousAt (J X) z := (step_smooth hX (some 0)).continuousAt
  filter_upwards [hX',hf',continuousAt_const.eventually_lt jp hJ] with p hx hf hj
  exact recover_step hx hf (ne_of_gt hj) i

variable {S : Type} {z : S → Point} {N : ℕ}
  {X : S → Point → ℝ} {f v : S → Point → E}

theorem recover_bound (hX : SmoothJetBound z (N+1) X)
    (hv : SmoothJetBound z (N+1) v) {m M : ℝ}
    (hm : 0 < m) (hJ : ∀ p, J (X p) (z p) ∈ Icc m M) (i : Fin 3) :
    SmoothJetBound z N (fun p => recover (X p) i (v p)) := by
  have hI := (hX.diff (some 0)).inv hm hJ
  have hn := hI.smul (hv.diff (some 0))
  by_cases hi : i = 0
  · simpa only [recover,hi,if_pos] using hn
  · have he : (fun p => recover (X p) i (v p)) =
        (fun p y => step (some i) (v p) y -
          step (some i) (X p) y • ((step (some 0) (X p) y)⁻¹ • step (some 0) (v p) y)) := by
      funext p y
      simp only [recover,if_neg hi,J]
    rw [he]
    exact (hv.diff (some i)).sub ((hX.diff (some i)).smul hn)

/-- Uniform pulled position jets and trace jets give uniform Cartesian
spatial trace jets, at a strictly positive spacing floor. The order on
the pulled data is exactly the requested physical order. -/
theorem spatial_word_bound (hX : SmoothJetBound z N X)
    (hf : ∀ p, ContDiffAt ℝ ∞ (f p) (map (X p) (z p)))
    (hv : SmoothJetBound z N (fun p => f p ∘ map (X p)))
    {m M : ℝ} (hm : 0 < m) (hJ : ∀ p, J (X p) (z p) ∈ Icc m M)
    (α : List (Fin 3)) (hα : α.length ≤ N) :
    Bound (fun p => jet (α.map some) (f p) (map (X p) (z p))) := by
  induction α generalizing N f with
  | nil => exact hv.2 [] (Nat.zero_le _)
  | cons i α ih =>
    cases N with
    | zero => simp at hα
    | succ N =>
      have hi := recover_bound hX hv hm hJ i
      have he (p : S) := (recover_germ (hX.1 p) (hf p) (hm.trans_le (hJ p).1) i).symm
      have hnext := hi.germ he
      exact ih hX.reduce (fun p => step_smooth (hf p) (some i)) hnext
        (by simp at hα; omega)

end CoreTrace
end MHDFourCusp.MHD.PressureWord.Ordinary

#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.recover_step
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.spatial_word_bound
