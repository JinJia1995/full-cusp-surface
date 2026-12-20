import FriedrichsRepoSourceLp
import Mathlib.Data.ENNReal.BigOperators

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 1200
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTransport_firstJet_formula
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (j k : Fin 3) (x : Cylinder3 p q) :
    cylinderJet ax [k] (fun x => A (V x) (cylinderJet ax [j] V x)) x =
      A (V x) (cylinderJet ax [j,k] V x) +
        (fderiv ℝ A (V x) (cylinderJet ax [k] V x)) (cylinderJet ax [j] V x) := by
  let z := cylinderSection x
  let g := mixed ax [j] (V ∘ cover3)
  have hg : ContDiff ℝ ∞ g := Cusp.Composition.smooth ax [j] hV
  have he : ((fun x => A (V x) (cylinderJet ax [j] V x)) ∘ cover3) =
      fun y => (A ∘ V ∘ cover3) y (g y) := by
    funext y
    exact congrArg (A (V (cover3 y))) (cylinderJet_cover3 ax [j] V y)
  change mixed ax [k] ((fun x => A (V x) (cylinderJet ax [j] V x)) ∘ cover3) z = _
  rw [he]
  change fderiv ℝ (fun y => (A ∘ V ∘ cover3) y (g y)) z (ax k) = _
  have hd := (((hA.differentiable (by simp) ((V ∘ cover3) z)).hasFDerivAt.comp z
    ((hV.differentiable (by simp) z).hasFDerivAt)).clm_apply
      ((hg.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hval : (V ∘ cover3) z = V x := congrArg V (cover3_cylinderSection x)
  rw [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, hval]
  simp only [Function.comp_apply, show V (cover3 z) = V x from hval]
  rfl

theorem cylinderTransport_firstJet_norm
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    {K L M : ℝ≥0} (hK : ∀ z, ‖A z‖ ≤ K) (hL : LipschitzWith L A)
    (j k : Fin 3) (hM : ∀ x, ‖cylinderJet ax [j] V x‖ ≤ M)
    (h1 : MemLp (cylinderJet ax [k] V) 2 volume)
    (h2 : MemLp (cylinderJet ax [j,k] V) 2 volume) :
    eLpNorm (cylinderJet ax [k] (fun x => A (V x) (cylinderJet ax [j] V x))) 2 volume ≤
      (K : ℝ≥0∞) * eLpNorm (cylinderJet ax [j,k] V) 2 volume +
      (↑(L*M) : ℝ≥0∞) * eLpNorm (cylinderJet ax [k] V) 2 volume := by
  let X := fun x => A (V x) (cylinderJet ax [j,k] V x)
  let Y := fun x => (fderiv ℝ A (V x) (cylinderJet ax [k] V x)) (cylinderJet ax [j] V x)
  have hVm : Measurable V := by
    simpa only [Function.comp_def, cover3_cylinderSection] using
      hV.continuous.measurable.comp (measurable_cylinderSection (p := p) (q := q))
  have hx : AEStronglyMeasurable X volume := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
    (hA.continuous.comp_aestronglyMeasurable hVm.aestronglyMeasurable) h2.1
  have hYcoeff : AEStronglyMeasurable (fun x => fderiv ℝ A (V x) (cylinderJet ax [k] V x)) volume :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] E)).aestronglyMeasurable_comp₂
      ((hA.continuous_fderiv (by simp)).comp_aestronglyMeasurable hVm.aestronglyMeasurable) h1.1
  have hy : AEStronglyMeasurable Y volume := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
    hYcoeff (measurable_cylinderJet ax [j] V hV).aestronglyMeasurable
  have hbX : eLpNorm X 2 volume ≤ (K : ℝ≥0∞) * eLpNorm (cylinderJet ax [j,k] V) 2 volume := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    exact Filter.Eventually.of_forall fun x => ((A (V x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
  have hbY : eLpNorm Y 2 volume ≤ (↑(L*M) : ℝ≥0∞) * eLpNorm (cylinderJet ax [k] V) 2 volume := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    apply Filter.Eventually.of_forall
    intro x
    calc
      ‖Y x‖ ≤ ‖fderiv ℝ A (V x) (cylinderJet ax [k] V x)‖ * ‖cylinderJet ax [j] V x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L : ℝ) * ‖cylinderJet ax [k] V x‖) * (M : ℝ) :=
        mul_le_mul (((fderiv ℝ A (V x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _)))
          (hM x) (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))
      _ = _ := by
        change (L : ℝ) * ‖cylinderJet ax [k] V x‖ * (M : ℝ) = (L : ℝ) * (M : ℝ) * ‖cylinderJet ax [k] V x‖
        ring
  rw [show cylinderJet ax [k] (fun x => A (V x) (cylinderJet ax [j] V x)) = X+Y from
    funext fun x => cylinderTransport_firstJet_formula V hV A hA j k x]
  exact (eLpNorm_add_le hx hy (by norm_num)).trans (add_le_add hbX hbY)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTransport_firstJet_formula
#print axioms Cusp.LocalConstruction.cylinderTransport_firstJet_norm
