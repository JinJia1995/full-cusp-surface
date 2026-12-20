import FriedrichsKernelJetIdentity
import FriedrichsActualSourceValue
import ValueRate

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- The highest jet is the differentiated smoother applied to the
actual unsmoothed jet. No order-seven unsmoothed norm enters. -/
theorem repoDerivativeCLM_on_actual_jet
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (α : List (Fin 3)) (hJ : ∀ β, β.length ≤ α.length → MemLp (cylinderJet ax β u) 2 volume)
    (j : Fin 3) :
    (⇑(repoDerivativeCLM hr i hp hq (ax j) ((hJ α le_rfl).toLp (cylinderJet ax α u))) :
      Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax (j::α) (coveredKernel (Cusp.Cartesian.kernel hr i)
        ((hJ [] (by simp)).toLp (cylinderJet ax [] u))) := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let U := (hJ [] (by simp)).toLp (cylinderJet ax [] u)
  let V := (hJ α le_rfl).toLp (cylinderJet ax α u)
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hzero : ∀ z ∉ kernelCell p q, k z = 0 := fun z hx =>
    image_eq_zero_of_nmem_tsupport (fun hz => hx (hs hz))
  have hU : coveredKernel k U = coveredKernel k (cylinderJet ax [] u) := by
    funext x
    exact coveredKernel_congr k hzero _ _ (hJ [] (by simp)).coeFn_toLp x
  have hV : coveredKernel k V = coveredKernel k (cylinderJet ax α u) := by
    funext x
    exact coveredKernel_congr k hzero _ _ (hJ α le_rfl).coeFn_toLp x
  have h := coveredKernel_commute_smooth_jets k hk hc u hu
    (fun β => cylinderJet ax β u) α.length hJ (fun β _ x => cylinderJet_cover3 ax β u x) α le_rfl
  rw [← hU, ← hV] at h
  refine (repoDerivativeCLM_ae_jet hr i hp hq j V).trans ?_
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
  simp only [cylinderJet_cover3, mixed_cons]
  change directional ax j (coveredKernel k V ∘ cover3) z =
    mixed ax α (directional ax j (coveredKernel k U ∘ cover3)) z
  rw [← Cusp.ValueRate.commute ax j α (coveredKernel_contDiff hc hk (Lp.memLp U)), h]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoDerivativeCLM_on_actual_jet
