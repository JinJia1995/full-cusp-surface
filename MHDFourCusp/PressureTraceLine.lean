import MHDFourCusp.PressureTraceContact
import MHDFourCusp.PressureLabelSlope
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Differentiating the terminal trace along a label line

The variable s is a displacement from the selected point. We only
use its open interval in the cell. The definition outside the
interval lets us take ordinary derivatives at each interior point.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}
open Hierarchy (translate translate_eq in_cell)
open PressureEnergy (line vec)
variable {x : Cell b} {f g v : Cell b → Q} {X : Cell b → ℝ} {K W : Set Q}

def interval (x : Cell b) := Ioo (b.lo 0 - x.val 0) (b.hi 0 - x.val 0)

open scoped Classical in
def move (x : Cell b) (s : ℝ) : Cell b :=
  if hs : s ∈ interval x then ⟨translate x s,in_cell x.property (Ioo_subset_Icc_self hs)⟩
  else x

theorem move_eq (hs : s ∈ interval x) :
    (move x s).val = translate x s := by simp [move,hs]

@[simp] theorem move_zero (x : Cell b) : move x 0 = x := by
  by_cases hs : 0 ∈ interval x
  · exact Subtype.ext (by simp [move_eq hs,translate])
  · simp [move,hs]

theorem move_cont (x : Cell b) : ContinuousOn (move x) (interval x) := by
  rw [continuousOn_iff_continuous_restrict]
  apply Continuous.subtype_mk
  change Continuous (fun s : interval x => (move x s.val).val)
  have he : (fun s : interval x => (move x s.val).val) =
      (fun s : interval x => translate x s.val) := funext fun s => move_eq s.property
  rw [he]
  unfold translate
  fun_prop

theorem line_eq (hs : s ∈ interval x) (t : ℝ) :
    event t (move x s) = line (event t x) .a s := by
  rw [move_eq hs,translate_eq]

theorem derive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (hs : s ∈ interval x)
    (hd : DifferentiableAt ℝ F (event t (move x s))) :
    HasDerivAt (fun a => F (event t (move x a)))
      (step normalIndex F (event t (move x s))) s := by
  rw [line_eq hs] at hd ⊢
  have ht : HasDerivAt (line (event t x) .a) (vec .a) s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vec .a)).const_add (event t x)
  apply (hd.hasFDerivAt.comp_hasDerivAt s ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo _ _ from hs)] with a ha
  exact congrArg F (line_eq ha t)

def spacingMap : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

namespace Until
variable (w : Until b q c Y)
include w

theorem along (hf : TendstoUniformly (values b q β) f (𝓝[<] b.stop))
    (hg : TendstoUniformly (values b q (normalIndex::β)) g (𝓝[<] b.stop))
    (hs : s ∈ interval x) :
    HasDerivAt (f ∘ move x) (g (move x s)) s := by
  refine hasDerivAt_of_tendstoUniformlyOn (s := interval x) (g' := g ∘ move x) isOpen_Ioo
    (hg.comp (move x)).tendstoUniformlyOn ?_
    (fun a _ => (hf.comp (move x)).tendsto_at a) hs
  filter_upwards [Ico_mem_nhdsLT w.before] with t ht a ha
  have hd := (w.smooth ht (move x a)).packed
  change HasDerivAt (fun d => jet β (state q) (event t (move x d)))
    (jet (normalIndex::β) (state q) (event t (move x a))) a
  rw [jet_cons,commute hd]
  exact derive ha ((jet_smooth hd β).differentiableAt (by simp))

theorem graph (hf : TendstoUniformly (values b q []) f (𝓝[<] b.stop))
    (hx : TendstoUniformly (fun t (x : Cell b) => q.Φ (event t x)) X (𝓝[<] b.stop))
    (hs : s ∈ interval x) :
    HasDerivAt (X ∘ move x) ((f (move x s)).2.1.1) s := by
  have hu := spacingMap.uniformContinuous.comp_tendstoUniformly hf
  refine hasDerivAt_of_tendstoUniformlyOn (s := interval x)
    (g' := (spacingMap ∘ f) ∘ move x) isOpen_Ioo
    (hu.comp (move x)).tendstoUniformlyOn ?_
    (fun a _ => (hx.comp (move x)).tendsto_at a) hs
  filter_upwards [Ico_mem_nhdsLT w.before] with t ht a ha
  exact derive (t := t) (F := q.Φ) ha
    ((w.smooth ht (move x a)).graph.differentiableAt (by simp))

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
