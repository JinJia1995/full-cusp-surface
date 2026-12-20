import FriedrichsRepoPairResidual
import FriedrichsRepoActualSlope
import FriedrichsPhysicalCoefficient
import FriedrichsDifferenceEnergy

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r₁ r₂ : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Pointwise energy comparison of two actual Friedrichs paths at
possibly unequal radii, expressed as an affine bound on squared energy. -/
theorem repo_pair_L2_energy_slope
    (hr₁ : 0 < r₁) (i₁ : ℕ) (hp₁ : r₁ ≤ p/2) (hq₁ : r₁ ≤ q/2)
    (hr₂ : 0 < r₂) (i₂ : ℕ) (hp₂ : r₂ ≤ p/2) (hq₂ : r₂ ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (U V : ℝ → L2Cylinder p q E) (t : ℝ)
    (hU : HasDerivAt U (repoApproximateRhs hr₁ i₁ hp₁ hq₁ f hf A K L hA hK b (U t)) t)
    (hV : HasDerivAt V (repoApproximateRhs hr₂ i₂ hp₂ hq₂ f hf A K L hA hK b (V t)) t)
    (u v : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3)) (hv : ContDiff ℝ ∞ (v ∘ cover3))
    (hue : (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u)
    (hve : (⇑(V t) : Cylinder3 p q → E) =ᵐ[volume] v)
    (J Q : Fin 3 → L2Cylinder p q E)
    (hJ : ∀ j, (⇑(J j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] u)
    (hQ : ∀ j, (⇑(Q j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] v)
    (M : ℝ≥0) (hM : ∀ j x, ‖cylinderJet ax [j] (fun y => f y +
      coveredKernel (Cusp.Cartesian.kernel hr₁ i₁) (U t) y) x‖ ≤ M)
    (N : ℝ≥0) (hN : ∀ j, ∀ᵐ x ∂volume, ‖(Q j + b j) x‖ ≤ N)
    {F G : ℝ}
    (hF : ‖repoApproximateRhs hr₁ i₁ hp₁ hq₁ f hf A K L hA hK b (U t) +
      repoFrozenTransport hr₁ i₁ hp₁ hq₁ f hf A K L hA hK (U t) (fun j => J j+b j)‖ ≤ F)
    (hG : ‖repoApproximateRhs hr₂ i₂ hp₂ hq₂ f hf A K L hA hK b (V t) +
      repoFrozenTransport hr₂ i₂ hp₂ hq₂ f hf A K L hA hK (V t) (fun j => Q j+b j)‖ ≤ G) :
    let S := fun t => repoSmoothedMetric hr₁ i₁ hp₁ hq₁ f hf B hB K₀ hK₀ (U t)
    let w := fun t => U t - V t
    let energy := fun t => ⟪S t (w t),w t⟫_ℝ
    let D := (L₀ : ℝ)*∑ j : Fin 3, (K j : ℝ)*(M : ℝ)
    let ρ := fun j => ((((L₀*K j+K₀*L j)*(3*M) : ℝ≥0) : ℝ)/2)
    let l := ∑ j : Fin 3, (L j : ℝ)*(N : ℝ)
    let err := F+G+l*((Cusp.Cartesian.smoothingBump 2 hr₁ i₁).rOut * (∑ j, ‖J j‖) +
      (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).rOut * (∑ j, ‖Q j‖))
    HasDerivAt energy (deriv energy t) t ∧
    c * ‖w t‖^2 ≤ energy t ∧
    |deriv energy t| ≤ ((D+2*(∑ j, ρ j)+2*K₀*l+K₀)/c)*energy t + K₀*err^2 := by
  classical
  intro S w energy D ρ l err
  let V₁ := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr₁ i₁) (U t) x
  let V₂ := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr₂ i₂) (V t) x
  let d := repoKernelCLM hr₂ i₂ hp₂ hq₂ (V t) - repoKernelCLM hr₁ i₁ hp₁ hq₁ (U t)
  obtain ⟨hda,hdn⟩ := repo_smoothed_difference_L2 hr₂ i₂ hp₂ hq₂ hr₁ i₁ hp₁ hq₁
    f v u hv hu (V t) (U t) hve hue Q J hQ hJ
  have ha₁ : ∀ j, AEStronglyMeasurable (A j ∘ V₁) volume := fun j =>
    approximateCoeff_measurable (Cusp.Cartesian.kernel hr₁ i₁)
      (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).hasCompactSupport_normed
      (repoKernel_tsupport_cell hr₁ i₁ hp₁ hq₁) f hf _ (hA j).continuous _
  have ha₂ : ∀ j, AEStronglyMeasurable (A j ∘ V₂) volume := fun j =>
    approximateCoeff_measurable (Cusp.Cartesian.kernel hr₂ i₂)
      (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).hasCompactSupport_normed
      (repoKernel_tsupport_cell hr₂ i₂ hp₂ hq₂) f hf _ (hA j).continuous _
  have hBm : AEStronglyMeasurable (B ∘ V₁) volume :=
    approximateCoeff_measurable (Cusp.Cartesian.kernel hr₁ i₁)
      (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).hasCompactSupport_normed
      (repoKernel_tsupport_cell hr₁ i₁ hp₁ hq₁) f hf _ hB.continuous _
  obtain ⟨R,hR,hRN⟩ := frozen_pair_residual V₁ V₂ d hda A K L hA hK ha₁ ha₂ J Q b N hN
    (repoApproximateRhs hr₁ i₁ hp₁ hq₁ f hf A K L hA hK b (U t))
    (repoApproximateRhs hr₂ i₂ hp₂ hq₂ f hf A K L hA hK b (V t)) hF hG
  have hl : 0 ≤ l := Finset.sum_nonneg fun j _ => mul_nonneg (L j).2 N.2
  have hRN' : ‖R‖ ≤ l*‖w t‖+err := hRN.trans (by
    have hh := mul_le_mul_of_nonneg_left hdn hl
    rw [norm_sub_rev (V t) (U t)] at hh
    change l * ‖d‖ ≤ _ at hh
    have he : ‖w t‖ = ‖U t-V t‖ := rfl
    rw [he]
    dsimp only [err]
    linarith only [hh])
  let P := fun j => coefficientLp (A j ∘ V₁) (ha₁ j)
        (Filter.Eventually.of_forall fun x => hK j (V₁ x)) (J j-Q j)
  have hw : HasDerivAt w (-(∑ j, P j)+R) t := by rw [← hR]; exact hU.sub hV
  obtain ⟨S',hS,hDS⟩ := repo_metric_time_under_low_jet hr₁ i₁ hp₁ hq₁ f hf hfs A K L hA hK b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp U t hU (fun _ => (M : ℝ)) (fun _ => M.2) hM
  have hSS : HasDerivAt S S' t := hS
  have hSym : ∀ x y, ⟪S t x,y⟫_ℝ = ⟪x,S t y⟫_ℝ :=
    coefficientCLM_selfadjoint (B ∘ V₁) hBm _ (Filter.Eventually.of_forall fun x => hBS (V₁ x))
  obtain ⟨hSK,hSco⟩ := repoSmoothedMetric_bounds hr₁ i₁ hp₁ hq₁ f hf B hB K₀ hK₀ hCo (U t)
  have hV₁s : ContDiff ℝ ∞ (V₁ ∘ cover3) := hfs.add (coveredKernel_contDiff
    (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).hasCompactSupport_normed
    (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).contDiff_normed (Lp.memLp (U t)))
  have hGrad z j : ‖fderiv ℝ (V₁ ∘ cover3) z (ax j)‖ ≤ M := by
    have h := hM j (cover3 z)
    rw [cylinderJet_cover3] at h
    exact h
  have hPa (j : Fin 3) : |⟪S t (w t),P j⟫_ℝ| ≤ ρ j * ‖w t‖^2 := by
    have hwv : ContDiff ℝ ∞ ((fun x => u x-v x) ∘ cover3) := hu.sub hv
    have hwa : (⇑(w t) : Cylinder3 p q → E) =ᵐ[volume] fun x => u x-v x := by
      filter_upwards [Lp.coeFn_sub (U t) (V t),hue,hve] with x h₀ h₁ h₂
      exact h₀.trans (congrArg₂ (·-·) h₁ h₂)
    have hwa' : (⇑(J j-Q j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] (fun x => u x-v x) := by
      filter_upwards [Lp.coeFn_sub (J j) (Q j),hJ j,hQ j] with x h₀ h₁ h₂
      have he := congrFun (mixed_sub ax [j] hu hv) (cylinderSection x)
      exact h₀.trans ((congrArg₂ (·-·) h₁ h₂).trans he.symm)
    exact physical_pair_of_state_gradient V₁ (hV₁s.of_le (by simp)) B (A j) hB ((hAs j).of_le (by simp))
      hBm (ha₁ j) hK₀ (hK j) hL₀ (hA j) hGrad (fun x => hBS (V₁ x)) (fun x => hBA j (V₁ x))
      j (fun x => u x-v x) (w t) (J j-Q j) hwv hwa hwa'
  refine ⟨(weighted_energy_hasDerivAt hSS hw hSym).differentiableAt.hasDerivAt, hSco (w t), ?_⟩
  exact weighted_difference_energy_slope P R ρ hSS hw hSym hc K₀.2 (by positivity) hl
    (fun j => by positivity) (hSco (w t)) hSK hDS hRN' hPa

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_pair_L2_energy_slope
