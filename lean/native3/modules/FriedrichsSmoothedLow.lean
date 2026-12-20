import FriedrichsCylinderEmbedding
import FriedrichsSmoothJetCommute
import FriedrichsScaledOperator
import Mathlib.MeasureTheory.Function.L2Space

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integral_sq_lp (u : L2Cylinder p q E) :
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq (u x)).symm)

/-- The low spatial jets of the actual normalized convolution are
bounded by the unsmoothed H⁶ slice size. The constant depends on the
cylinder but is independent of the smoothing radius. -/
theorem repoKernel_low_from_six :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r) (i : ℕ), (r ≤ p/2) → (r ≤ q/2) →
      ∀ (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ (J : List (Fin 3) → Cylinder3 p q → E) (M : ℝ), 0 ≤ M →
      (∀ α, α.length ≤ 6 → MemLp (J α) 2 volume) →
      (∀ α, α.length ≤ 6 → ∀ y, J α (cover3 y) = mixed ax α (u ∘ cover3) y) →
      (∀ α, α.length ≤ 6 → (∫ y, ‖J α y‖^2) ≤ M) →
      ∀ (x : Point 2) (α : List (Fin 3)), α.length ≤ 3 →
        ‖mixed ax α (coveredKernel (Cusp.Cartesian.kernel hr i) (J []) ∘ cover3) x‖
          ≤ C * Real.sqrt M := by
  obtain ⟨C,hC,h⟩ := cylinder_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro r hr i hp hq u hu J M hM hJL hJ hB
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  have hk : ContDiff ℝ ∞ k := (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
  have hkc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hks := repoKernel_tsupport_cell hr i hp hq
  let J' := fun α => coveredKernel k (J α)
  have hAE (α : List (Fin 3)) (hα : α.length ≤ 6) :
      ⇑(repoKernelCLM hr i hp hq ((hJL α hα).toLp (J α))) =ᵐ[volume] J' α := by
    let v := (hJL α hα).toLp (J α)
    have eq : coveredKernel k v = J' α := by
      funext y
      exact coveredKernel_congr k
        (fun z hz => image_eq_zero_of_nmem_tsupport (fun h => hz (hks h)))
        _ _ (hJL α hα).coeFn_toLp y
    exact (compactKernel_ae k hk.continuous hkc hks v).trans (Filter.EventuallyEq.of_eq eq)
  apply h (coveredKernel k (J []) ∘ cover3) (coveredKernel_contDiff hkc hk (hJL [] (by decide)))
    J' M hM
  · intro α hα
    exact MemLp.ae_eq (hAE α hα) (Lp.memLp _)
  · intro α hα y
    exact congrFun (coveredKernel_commute_smooth_jets k hk hkc u hu J 6 hJL hJ α hα) y
  · intro α hα
    let v := (hJL α hα).toLp (J α)
    let w := repoKernelCLM hr i hp hq v
    have e₁ : (∫ y, ‖J' α y‖^2) = ‖w‖^2 :=
      (integral_congr_ae ((hAE α hα).symm.fun_comp (fun z => ‖z‖^2))).trans (integral_sq_lp w)
    have e₂ : ‖v‖^2 = ∫ y, ‖J α y‖^2 :=
      (integral_sq_lp v).symm.trans
        (integral_congr_ae ((hJL α hα).coeFn_toLp.fun_comp (fun z => ‖z‖^2)))
    rw [e₁]
    exact (pow_le_pow_left₀ (norm_nonneg _) (repoKernelCLM_contraction hr i hp hq v) 2).trans
      (e₂.trans_le (hB α hα))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernel_low_from_six
