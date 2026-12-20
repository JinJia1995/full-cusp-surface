import FriedrichsRepoUniformDefect
import FriedrichsFrozenCompare

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal
noncomputable section
variable {p q r₁ r₂ : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Different smoothers on the two sides do not change the driver norm
in the transport comparison, except by the first-moment defect. -/
theorem repo_smoothed_difference_L2
    (hr₁ : 0 < r₁) (i₁ : ℕ) (hp₁ : r₁ ≤ p/2) (hq₁ : r₁ ≤ q/2)
    (hr₂ : 0 < r₂) (i₂ : ℕ) (hp₂ : r₂ ≤ p/2) (hq₂ : r₂ ≤ q/2)
    (f u v : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (hv : ContDiff ℝ ∞ (v ∘ cover3))
    (U V : L2Cylinder p q E)
    (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (hV : (⇑V : Cylinder3 p q → E) =ᵐ[volume] v)
    (J Q : Fin 3 → L2Cylinder p q E)
    (hJ : ∀ j, (⇑(J j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] u)
    (hQ : ∀ j, (⇑(Q j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] v) :
    let d := repoKernelCLM hr₁ i₁ hp₁ hq₁ U - repoKernelCLM hr₂ i₂ hp₂ hq₂ V
    (⇑d : Cylinder3 p q → E) =ᵐ[volume] (fun x =>
      (f x + coveredKernel (Cusp.Cartesian.kernel hr₁ i₁) U x) -
      (f x + coveredKernel (Cusp.Cartesian.kernel hr₂ i₂) V x)) ∧
    ‖d‖ ≤ ‖U-V‖ + (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).rOut * (∑ j, ‖J j‖) +
      (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).rOut * (∑ j, ‖Q j‖) := by
  intro d
  let Ju := repoKernelCLM hr₁ i₁ hp₁ hq₁ U
  let Jv := repoKernelCLM hr₂ i₂ hp₂ hq₂ V
  have hu' : (⇑Ju : Cylinder3 p q → E) =ᵐ[volume] coveredKernel (Cusp.Cartesian.kernel hr₁ i₁) U :=
    compactKernel_ae _ _ _ (repoKernel_tsupport_cell hr₁ i₁ hp₁ hq₁) U
  have hv' : (⇑Jv : Cylinder3 p q → E) =ᵐ[volume] coveredKernel (Cusp.Cartesian.kernel hr₂ i₂) V :=
    compactKernel_ae _ _ _ (repoKernel_tsupport_cell hr₂ i₂ hp₂ hq₂) V
  constructor
  · filter_upwards [Lp.coeFn_sub Ju Jv,hu',hv'] with x hx hx₁ hx₂
    rw [hx,Pi.sub_apply,hx₁,hx₂,add_sub_add_left_eq_sub]
  · have ha := repoKernel_consistency_of_first_jets hr₁ i₁ hp₁ hq₁ u hu U hU J hJ
    have hb := repoKernel_consistency_of_first_jets hr₂ i₂ hp₂ hq₂ v hv V hV Q hQ
    have he : d = (U-V)+(Ju-U)-(Jv-V) := by dsimp [d,Ju,Jv]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_left ha _)) hb)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_smoothed_difference_L2
