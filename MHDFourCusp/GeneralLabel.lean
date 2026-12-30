import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuity of all derivatives in the longitudinal label

Parameters vary in a topological space. Derivatives are taken only in
the real label. In particular, no differentiable choice of minimizer
is needed for a compact family of initial profiles.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.General
open scoped ContDiff

variable {A Z E F : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def LabelJets (f : A → ℝ → E) : Prop :=
  (∀ p, ContDiff ℝ ∞ (f p)) ∧
  ∀ n, Continuous fun z : A × ℝ => iteratedDeriv n (f z.1) z.2

namespace LabelJets
variable {f g : A → ℝ → E}

theorem joint (hf : LabelJets f) : Continuous fun z : A × ℝ => f z.1 z.2 := by
  simpa only [iteratedDeriv_zero] using hf.2 0

theorem const {b : A → E} (hb : Continuous b) : LabelJets fun p (_ : ℝ) => b p := by
  refine ⟨fun _ => contDiff_const,?_⟩
  have hz (v : E) (n : ℕ) : iteratedDeriv (n+1) (fun _ : ℝ => v) = (fun _ => 0) := by
    induction n with
    | zero => rw [iteratedDeriv_succ,iteratedDeriv_zero,deriv_const']
    | succ n ih => rw [iteratedDeriv_succ,ih,deriv_const']
  rintro (_|n)
  · simp only [iteratedDeriv_zero]
    exact hb.comp continuous_fst
  · simp_rw [hz]
    exact continuous_const

theorem param (hf : LabelJets f) {θ : Z → A} (hθ : Continuous θ) :
    LabelJets (fun z => f (θ z)) :=
  ⟨fun z => hf.1 (θ z),fun n => (hf.2 n).comp ((hθ.comp continuous_fst).prodMk continuous_snd)⟩

theorem shift (hf : LabelJets f) {s : A → ℝ} (hs : Continuous s) :
    LabelJets (fun p x => f p (x+s p)) := by
  refine ⟨fun p => (hf.1 p).comp (contDiff_id.add contDiff_const),fun n => ?_⟩
  simp_rw [iteratedDeriv_comp_add_const]
  exact (hf.2 n).comp (continuous_fst.prodMk (continuous_snd.add (hs.comp continuous_fst)))

theorem slope (hf : LabelJets f) : LabelJets (fun p => deriv (f p)) := by
  refine ⟨fun p => (contDiff_infty_iff_deriv.mp (hf.1 p)).2,fun n => ?_⟩
  simpa only [iteratedDeriv_succ'] using hf.2 (n+1)

private theorem sum_deriv (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hg : ∀ p, ContDiff ℝ ∞ (g p))
    {n : ℕ} (hc : Continuous fun z : A × ℝ => iteratedDeriv n (f z.1) z.2)
    (hc' : Continuous fun z : A × ℝ => iteratedDeriv n (g z.1) z.2) :
    Continuous fun z : A × ℝ => iteratedDeriv n (fun x => f z.1 x + g z.1 x) z.2 := by
  have he (p : A) (x : ℝ) : iteratedDeriv n (fun y => f p y + g p y) x =
      iteratedDeriv n (f p) x + iteratedDeriv n (g p) x :=
    iteratedDeriv_add (contDiff_infty.mp (hf p) n |>.contDiffAt)
      (contDiff_infty.mp (hg p) n |>.contDiffAt)
  simp_rw [he]
  exact hc.add hc'

theorem add (hf : LabelJets f) (hg : LabelJets g) :
    LabelJets (fun p x => f p x + g p x) :=
  ⟨fun p => (hf.1 p).add (hg.1 p),fun n => sum_deriv hf.1 hg.1 (hf.2 n) (hg.2 n)⟩

theorem neg (hf : LabelJets f) : LabelJets (fun p x => -f p x) := by
  refine ⟨fun p => (hf.1 p).neg,fun n => ?_⟩
  simp_rw [iteratedDeriv_neg]
  exact (hf.2 n).neg

theorem sum {ι : Type*} {s : Finset ι} {H : ι → A → ℝ → E}
    (h : ∀ i ∈ s, LabelJets (H i)) :
    LabelJets (fun p x => ∑ i ∈ s, H i p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem clm_apply {L : A → ℝ → E →L[ℝ] F} (hL : LabelJets L) (hf : LabelJets f) :
    LabelJets (fun p x => L p x (f p x)) := by
  refine ⟨fun p => (hL.1 p).clm_apply (hf.1 p),?_⟩
  intro n
  induction n generalizing L f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hL.joint.clm_apply hf.joint
  | succ n ih =>
    have he (p : A) : deriv (fun x => L p x (f p x)) =
        fun x => deriv (L p) x (f p x) + L p x (deriv (f p) x) :=
      funext fun x => deriv_clm_apply ((hL.1 p).differentiable (by simp) x)
        ((hf.1 p).differentiable (by simp) x)
    simp_rw [iteratedDeriv_succ',he]
    exact sum_deriv (fun p => (hL.slope.1 p).clm_apply (hf.1 p))
      (fun p => (hL.1 p).clm_apply (hf.slope.1 p)) (ih hL.slope hf) (ih hL hf.slope)

theorem mul {u v : A → ℝ → ℝ} (hu : LabelJets u) (hv : LabelJets v) :
    LabelJets (fun p x => u p x * v p x) :=
  ((const (continuous_const (y := ContinuousLinearMap.mul ℝ ℝ))).clm_apply hu).clm_apply hv

end LabelJets
end MHDFourCusp.MHD.General
end
