import MHDFourCusp.PressureTopUniform

/-!
# Continuity of the separate source integrals

Keep the three residual pairings separate up to the spatial integral.
Smoothness on the strip suffices, with no assumption about estimates
or signs of the terms. In particular the order containing a derivative
of the energy is not needed to define any of the three integrals.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart)
open PressureEnergy (Dir Box)
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Point} {A : Point → E →L[ℝ] F} {Y : Point → E}

theorem terms_smooth (ha : ContDiffAt ℝ ∞ A x) (hy : ContDiffAt ℝ ∞ Y x)
    (k : ℕ) (α : Word) : ContDiffAt ℝ ∞ (terms k α A Y) x := by
  unfold terms
  induction Commutator.splits k α with
  | nil => exact contDiffAt_const
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((jet_smooth ha s.1).clm_apply (jet_smooth hy s.2)).add ih

theorem interior_smooth (ha : ContDiffAt ℝ ∞ A x) (hy : ContDiffAt ℝ ∞ Y x)
    (k : ℕ) (α : Word) : ContDiffAt ℝ ∞ (interior k α A Y) x := by
  unfold interior
  induction Commutator.splits k α with
  | nil => exact contDiffAt_const
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases he : s.2 = []
    · simp only [he, if_true, zero_add]; exact ih
    · simp only [if_neg he]
      exact ((jet_smooth ha s.1).clm_apply (jet_smooth hy s.2)).add ih

theorem nonlinear_smooth {f : E → F} (hy : ContDiffAt ℝ ∞ Y x)
    (hf : ContDiffAt ℝ ∞ f (Y x)) (α : Word) :
    ContDiffAt ℝ ∞ (nonlinear α f Y) x := by
  cases α with
  | nil => exact contDiffAt_const
  | cons i β =>
    exact terms_smooth ((hf.fderiv_right (m := ∞) (by simp)).comp x hy) (step_smooth hy i) 1 β

theorem other_smooth {T : E → Grad E →L[ℝ] F} (hy : ContDiffAt ℝ ∞ Y x)
    (ht : ContDiffAt ℝ ∞ T (Y x)) (α : Word) :
    ContDiffAt ℝ ∞ (other α T Y) x := by
  have ha := ht.comp x hy
  have hg (i : Index) := jet_smooth (gradient_smooth hy) (α.erase i)
  have hh : ContDiffAt ℝ ∞ (fun z i => if i = none then 0 else
      jet (α.erase none) (gradient Y) z i) x := by
    refine contDiffAt_pi.mpr ?_
    intro i
    by_cases hi : i = none
    · simp only [hi, if_true]; exact contDiffAt_const
    · simp only [if_neg hi]; exact contDiffAt_pi.mp (hg none) i
  have hc (i : Index) :
      ContDiffAt ℝ ∞ (fun z => single α (T ∘ Y) (gradient Y) z i) x := by
    simp only [single, ← Nat.cast_smul_eq_nsmul ℝ]
    exact contDiffAt_const.smul ((step_smooth ha i).clm_apply (hg i))
  unfold other
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  exact (contDiffAt_const.smul ((step_smooth ha none).clm_apply hh)).add
    (ContDiffAt.sum (f := fun i z => single α (T ∘ Y) (gradient Y) z i) (fun i _ => hc i))

theorem rest_smooth {T : E → Grad E →L[ℝ] F} {f : E → F} (hy : ContDiffAt ℝ ∞ Y x)
    (ht : ContDiffAt ℝ ∞ T (Y x)) (hf : ContDiffAt ℝ ∞ f (Y x)) (α : Word) :
    ContDiffAt ℝ ∞ (rest α T f Y) x :=
  (((nonlinear_smooth hy hf α).sub ((nonlinear_smooth hy ht α).clm_apply (gradient_smooth hy))).sub
    (other_smooth hy ht α)).sub (interior_smooth (ht.comp x hy) (gradient_smooth hy) 2 α)

namespace Smooth
open Top
variable {q : Chart} (h : Smooth q x)
include h

theorem error_smooth (α : Word) :
    ContDiffAt ℝ ∞ (error α (operator q.e) (forcing q.e) (state q)) x :=
  (jet_smooth ((forcing_smooth h.regular).comp x h.packed) α).sub
    (terms_smooth ((op_smooth h.regular).comp x h.packed) (gradient_smooth h.packed) 1 α)

theorem remainder_smooth (α : Word) : ContDiffAt ℝ ∞ (remainder q α) x := by
  have hz := jet_smooth h.packed α
  have hg : ContDiffAt ℝ ∞ (geometric q α) x := hz.fst.prodMk (hz.snd.fst.prodMk contDiffAt_const)
  have hf := ((forcing_smooth h.regular).fderiv_right (m := ∞) (by simp)).comp x h.packed
  have ht := ((op_smooth h.regular).fderiv_right (m := ∞) (by simp)).comp x h.packed
  have hm : ContDiffAt ℝ ∞ (minor q α) x :=
    (hf.clm_apply hg).sub ((ht.clm_apply hg).clm_apply (gradient_smooth h.packed))
  exact hm.add (rest_smooth h.packed (op_smooth h.regular) (forcing_smooth h.regular) α)


theorem tested_cont {w : Point → State} {f : Fin 2 → Point → State} (α : Word)
    (hw : ContDiffAt ℝ 1 w x) (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) :
    ContinuousAt (fun z => Coupling.test (Top.A q z) (c q z) (field q α z) (w z)
      (fun i => f i z)) x := by
  have hz := h.frame.Z (h.regular_column α)
  refine ContinuousAt.add (continuousAt_const.mul
    ((h.frame.A.clm_apply hz).clm_apply hw).continuousAt) ?_
  exact (ContDiffAt.sum (s := Finset.univ)
    (f := fun i y => 2 * Top.A q y (B q α i y) (f i y))
    (fun i _ => contDiffAt_const.mul
      ((h.frame.A.clm_apply (h.B_regular α i)).clm_apply (hf i)))).continuousAt

theorem fine_cont (α : Word) : ContinuousAt (fineWork q α) x := by
  let T := fun z => pieces (fine (remainder q α z))
  have hh := ((h.remainder_smooth α).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).snd.fst
  have hc (i) : ContDiffAt ℝ 1 (fun z => (T z).compat i) x :=
    contDiffAt_pi.mp hh.snd.fst i
  have hk (i) : ContDiffAt ℝ 1 (fun z => (T z).k i) x :=
    contDiffAt_pi.mp hh.snd.snd i
  have he : ContDiffAt ℝ 1 (fun z => Coupling.imageZ (c q z) (T z)) x :=
    h.frame.M.clm_apply (hh.fst.add (ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (base q).C i z ((T z).compat i))
      (fun i _ => (h.frame.C i).clm_apply (hc i))))
  have hy (i) : ContDiffAt ℝ 1 (fun z => Coupling.imageB (c q z) (T z) i) x :=
    (h.frame.M.clm_apply (hc i)).sub ((hk i).smul h.frame.R)
  exact h.tested_cont α he hy

theorem rough_cont (α : Word) : ContinuousAt (roughWork q α) x := by
  have he := ((h.error_smooth α).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).snd
  have hw (i) : ContDiffAt ℝ 1 (fun z => (source q α z).w i) x :=
    contDiffAt_pi.mp he.snd.snd.fst i
  have hk (i) : ContDiffAt ℝ 1 (fun z => (source q α z).k i) x :=
    contDiffAt_pi.mp he.fst.snd.snd i
  have hf (i) : ContDiffAt ℝ 1 (fun z => (c q z).ehat (source q α z) i) x :=
    (hw i).sub ((hk i).smul h.frame.V)
  have hz : ContDiffAt ℝ 1 (fun z => Coupling.roughZ (c q z) (source q α z)) x :=
    h.frame.J.smul (ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (base q).C i z ((c q z).ehat (source q α z) i))
      (fun i _ => (h.frame.C i).clm_apply (hf i)))
  have hy (i) : ContDiffAt ℝ 1 (fun z => Coupling.roughB (c q z) (source q α z) i) x :=
    h.frame.J.smul (hf i)
  exact h.tested_cont α hz hy

theorem mixed_cont (α : Word) : ContinuousAt (Top.mixed q α) x := by
  have hf := h.regular_column α
  have ht : ContDiffAt ℝ 1 (fun z => Coupling.transverse (c q z) (field q α z)) x :=
    ContDiffAt.sum (s := Finset.univ) (f := fun i z => (base q).C i z ((base q).Y (field q α) i z))
      (fun i _ => (h.frame.C i).clm_apply (h.frame.Y hf i))
  have hd := PressureEnergy.Graph.FrameC1.partial0 .t h.frame.J
  exact (continuousAt_const.mul hd.continuousAt).mul
    ((h.frame.A.clm_apply (h.frame.Z hf)).clm_apply ht).continuousAt

end Smooth

namespace Strip
open Top

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} (h : Strip b q cut)
include h

theorem fine_joint (α : Word) : b.Joint (fineWork q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).fine_cont α

theorem rough_joint (α : Word) : b.Joint (roughWork q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).rough_cont α

theorem mixed_joint (α : Word) : b.Joint (Top.mixed q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).mixed_cont α

theorem remaining_joint (α : Word) : b.Joint (remaining q α) :=
  ((h.mixed_joint α).add (h.fine_joint α)).add (h.rough_joint α)

end Strip
end MHDFourCusp.MHD.PressureWord
end
