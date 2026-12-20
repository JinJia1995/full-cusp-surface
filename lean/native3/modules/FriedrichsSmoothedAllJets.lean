import FriedrichsKernelJets
import FriedrichsCylinderSection

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- At a fixed radius, every jet of the inner smoothing is in L²
and bounded pointwise. This estimate is not uniform in the radius. -/
theorem smoothed_cylinderJet_fixed
    (k : Point 2 → ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ kernelCell p q) (u : L2Cylinder p q E)
    (α : List (Fin 3)) :
    MemLp (cylinderJet ax α (coveredKernel k u)) 2 volume ∧
    ∃ C : ℝ, ∀ x, ‖cylinderJet ax α (coveredKernel k u) x‖ ≤ C := by
  have he (x : Cylinder3 p q) :
      cylinderJet ax α (coveredKernel k u) x = coveredKernel (mixed ax α k) u x := by
    obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
    rw [cylinderJet_cover3]
    exact congrFun (coveredKernel_mixed k hk hc u (Lp.memLp u) α) z
  refine ⟨MemLp.ae_eq ?_ (Lp.memLp (mixedKernelCLM k hk hc hs α u)), ?_⟩
  · filter_upwards [mixedKernelCLM_ae k hk hc hs α u] with x hx
    exact hx.trans (he x).symm
  · let h := mixedKernel_smooth_support k hk α
    refine ⟨(eLpNorm (mixed ax α k) 2 (volume.restrict (kernelCell p q))).toReal * ‖u‖, fun x => ?_⟩
    rw [he]
    exact compactKernel_pointwise_norm _ h.1.continuous
      (hc.of_isClosed_subset isClosed_closure h.2) (h.2.trans hs) u x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.smoothed_cylinderJet_fixed
