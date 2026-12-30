import MHDFourCusp.GeneralJetCoefficients
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Nonlinear rows evaluated at the physical initial state

All label derivatives of these rows vary continuously with b, φ and ε
on the common oblique neighborhood. Only the state-space functions
are differentiated in the Faà di Bruno formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Set Topology
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A]

theorem LabelJets.compose {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → ℝ → E} (hf : LabelJets f) {G : E → F}
    (hg : ∀ p x, ContDiffAt ℝ ∞ G (f p x)) :
    LabelJets (fun p => G ∘ f p) := by
  refine ⟨fun p => contDiff_iff_contDiffAt.mpr fun x =>
    (hg p x).comp x (hf.1 p).contDiffAt,fun n => ?_⟩
  have hn (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have he (p : A) (x : ℝ) :
      iteratedDeriv n (G ∘ f p) x =
        ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length G (f p x)
          (fun j => iteratedDeriv (c.partSize j) (f p) x) := by
    simp only [iteratedDeriv,iteratedFDeriv_comp (hg p x) (hf.1 p).contDiffAt (hn n)]
    simp [FormalMultilinearSeries.taylorComp,ftaylorSeries,
      OrderedFinpartition.applyOrderedFinpartition_apply,Function.comp_def]
  simp_rw [he]
  apply continuous_finset_sum
  intro c _
  have h₁ : Continuous fun z : A × ℝ => iteratedFDeriv ℝ c.length G (f z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hg z.1 z.2).iteratedFDeriv_right (m := 0)
      (i := c.length) (by rw [zero_add]; exact hn _)).continuousAt.comp
      (f := fun z : A × ℝ => f z.1 z.2) hf.joint.continuousAt
  exact h₁.eval (continuous_pi fun j => hf.2 (c.partSize j))

def mode (b : ℝ) (φ : ℝ → State) (ε : ℝ) (i : Family) (x : ℝ) :=
  magnetosonicRow i (data b φ ε x) (deriv φ x)

def rowFirst (i : Family) := fderiv ℝ (magnetosonicRow i)
def rowSecond (i : Family) := fderiv ℝ (rowFirst i)

def modeSlope (b : ℝ) (φ : ℝ → State) (ε : ℝ) (i : Family) (x : ℝ) :=
  rowFirst i (data b φ ε x) (φ x) (deriv φ x)

def modeBend (b : ℝ) (φ : ℝ → State) (ε : ℝ) (i : Family) (x : ℝ) :=
  rowSecond i (data b φ ε x) (φ x) (φ x) (deriv φ x)

variable {b ε : A → ℝ} {φ : A → ℝ → State}

theorem data_jets (hb : Continuous b) (he : Continuous ε) (hf : LabelJets φ) :
    LabelJets fun p => data (b p) (φ p) (ε p) := by
  have h := he.smul (continuous_const (y := ContinuousLinearMap.id ℝ State))
  exact (LabelJets.const (background_smooth.continuous.comp hb)).add
    ((LabelJets.const h).clm_apply hf)

theorem mode_jets (hb : Continuous b) (he : Continuous ε) (hf : LabelJets φ)
    (hu : ∀ p x, data (b p) (φ p) (ε p) x ∈ oblique) (i : Family) :
    LabelJets (fun p => mode (b p) (φ p) (ε p) i) ∧
    LabelJets (fun p => modeSlope (b p) (φ p) (ε p) i) ∧
    LabelJets (fun p => modeBend (b p) (φ p) (ε p) i) := by
  have hd := data_jets hb he hf
  have h₀ (p : A) (x : ℝ) := magnetosonicRow_smooth i (hu p x)
  have h₁ (p : A) (x : ℝ) := (h₀ p x).fderiv_right (m := ∞) (by simp)
  have h₂ (p : A) (x : ℝ) := (h₁ p x).fderiv_right (m := ∞) (by simp)
  exact ⟨(hd.compose h₀).clm_apply hf.slope,
    ((hd.compose h₁).clm_apply hf).clm_apply hf.slope,
    (((hd.compose h₂).clm_apply hf).clm_apply hf).clm_apply hf.slope⟩

end MHDFourCusp.MHD.General
end
