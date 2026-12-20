import FriedrichsLocalLift
import Embedding

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "axes" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem mixedKernel_smooth_support (k : Point 2 → ℝ)
    (hk : ContDiff ℝ ∞ k) (α : List (Fin 3)) :
    ContDiff ℝ ∞ (Chain.mixed axes α k) ∧
      tsupport (Chain.mixed axes α k) ⊆ tsupport k := by
  induction α using List.reverseRecOn with
  | nil => exact ⟨hk, Subset.rfl⟩
  | append_singleton α j ih =>
    rw [Embedding.mixed_append]
    refine ⟨(ih.1.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const), ?_⟩
    apply Subset.trans _ ih.2
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (congrArg (fun D : Point 2 →L[ℝ] ℝ => D (axes j))
      (fderiv_of_not_mem_tsupport (𝕜 := ℝ) hn))

/-- Every fixed-scale jet is a bounded L² operator with a kernel supported
in the same cell as the original smoother. -/
def mixedKernelCLM (k : Point 2 → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ kernelCell p q) (α : List (Fin 3)) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  compactKernelCLM (Chain.mixed axes α k) (mixedKernel_smooth_support k hk α).1.continuous
    (hc.of_isClosed_subset isClosed_closure (mixedKernel_smooth_support k hk α).2)
    ((mixedKernel_smooth_support k hk α).2.trans hs)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem coveredKernel_mixed (k : Point 2 → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (v : Cylinder3 p q → E) (hv : MemLp v 2 volume)
    (α : List (Fin 3)) :
    Chain.mixed axes α (coveredKernel k v ∘ cover3) =
      coveredKernel (Chain.mixed axes α k) v ∘ cover3 := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α j ih =>
    rw [Embedding.mixed_append, Embedding.mixed_append, ih]
    funext x
    exact coveredKernel_derivative _ v (hc.of_isClosed_subset isClosed_closure (mixedKernel_smooth_support k hk α).2)
      ((mixedKernel_smooth_support k hk α).1.of_le (by simp)) (locallyIntegrable_cover3 hv) x _

theorem mixedKernelCLM_ae (k : Point 2 → ℝ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ kernelCell p q) (α : List (Fin 3)) (u : L2Cylinder p q E) :
    ⇑(mixedKernelCLM k hk hc hs α u) =ᵐ[volume]
      coveredKernel (Chain.mixed axes α k) u :=
  compactKernel_ae _ _ _ _ _

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.mixedKernelCLM
#print axioms Cusp.LocalConstruction.coveredKernel_mixed
#print axioms Cusp.LocalConstruction.mixedKernelCLM_ae
