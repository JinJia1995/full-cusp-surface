import FriedrichsKernelJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain Cusp.Cartesian
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [FiniteDimensional ℝ E]

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [FiniteDimensional ℝ E] in
theorem smooth_weakPartial (f : Point 2 → E) (hf : ContDiff ℝ ∞ f) (v : Point 2) :
    WeakPartial f (fun x => fderiv ℝ f x v) v := by
  intro ψ hψ hK
  have hcψ := (hψ.continuous_fderiv (by simp)).clm_apply (g := fun _ => v) continuous_const
  have hcf := (hf.continuous_fderiv (by simp)).clm_apply (g := fun _ => v) continuous_const
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hcψ.smul hf.continuous).integrable_of_hasCompactSupport
      ((hK.fderiv_apply ℝ v).smul_right))
    ((hψ.continuous.smul hcf).integrable_of_hasCompactSupport hK.smul_right)
    ((hψ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hK.smul_right)
    (hψ.differentiable (by simp)) (hf.differentiable (by simp)), neg_add_cancel]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
/-- On a smooth slice with given L² jets, differentiating the kernel
agrees with applying the undifferentiated kernel to the same jet.
The contraction estimate can thus be used without any radius losses. -/
theorem coveredKernel_commute_smooth_jets
    (k : Point 2 → ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (J : List (Fin 3) → Cylinder3 p q → E) (m : ℕ)
    (hLp : ∀ α, α.length ≤ m → MemLp (J α) 2 volume)
    (hJ : ∀ α, α.length ≤ m → ∀ x, J α (cover3 x) = mixed ax α (u ∘ cover3) x)
    (α : List (Fin 3)) (hα : α.length ≤ m) :
    Chain.mixed ax α (coveredKernel k (J []) ∘ cover3) =
      coveredKernel k (J α) ∘ cover3 := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α j ih =>
    have hpre : α.length ≤ m := by simp at hα; omega
    rw [Embedding.mixed_append, ih hpre]
    have hv : J α ∘ cover3 = mixed ax α (u ∘ cover3) :=
      funext (hJ α hpre)
    have hw : J (α ++ [j]) ∘ cover3 =
        fun x => fderiv ℝ (J α ∘ cover3) x (ax j) := by
      rw [hv]
      funext x
      change J (α ++ [j]) (cover3 x) = _
      rw [show J (α ++ [j]) (cover3 x) = _ from hJ _ hα x, Embedding.mixed_append]
      rfl
    have weak : WeakPartial (J α ∘ cover3)
        (J (α ++ [j]) ∘ cover3) (ax j) := by
      rw [hw, hv]
      exact smooth_weakPartial _ (Cusp.Composition.smooth ax α hu) _
    funext x
    have eq := weak.convolve (locallyIntegrable_cover3 (hLp α hpre))
      (locallyIntegrable_cover3 (hLp _ hα)) k hk hc x
    simpa only [directional, Function.comp_apply, coveredKernel_pullback] using eq

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coveredKernel_commute_smooth_jets
