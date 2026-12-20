import FriedrichsRepoBalancedDerivative
import FriedrichsRepoResidualSum
import FriedrichsRepoTimeBound
import FriedrichsRepoEnergyAssembly

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 1500
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6

def repoSmoothedMetric
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ : ℝ≥0) (hK₀ : ∀ y, ‖B y‖ ≤ K₀)
    (u : L2Cylinder p q E) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  smoothMetric (Cusp.Cartesian.kernel hr i)
    (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) f hf B hB K₀ hK₀ u

def repoSixEnergy
    (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ) : ℝ :=
  ∑ β ∈ sw, ⟪S t (W β t),W β t⟫_ℝ

omit [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)] in
theorem repoSmoothedMetric_bounds
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ : ℝ≥0) (hK₀ : ∀ y, ‖B y‖ ≤ K₀)
    {c : ℝ} (hco : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (u : L2Cylinder p q E) :
    ‖repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ u‖ ≤ K₀ ∧
    ∀ v, c * ‖v‖^2 ≤ ⟪repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ u v,v⟫_ℝ := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let V := fun x => f x + coveredKernel k u x
  let hBm : AEStronglyMeasurable (B ∘ V) volume :=
    approximateCoeff_measurable k (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (repoKernel_tsupport_cell hr i hp hq) f hf B hB.continuous u
  let hb := Filter.Eventually.of_forall (f := ae (volume : Measure (Cylinder3 p q)))
    (fun x => hK₀ (V x))
  change ‖coefficientCLM (B ∘ V) hBm hb‖ ≤ K₀ ∧
    ∀ v, c * ‖v‖^2 ≤ ⟪coefficientCLM (B ∘ V) hBm hb v,v⟫_ℝ
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ K₀.2 (fun u => coefficientLp_norm (B ∘ V) hBm hb u), ?_⟩
  exact coefficientCLM_quadratic_lower (B ∘ V) hBm hb (Filter.Eventually.of_forall fun x => hco (V x))

/-- Closes the differential inequality at an actual point of a
Friedrichs trajectory, below the chosen six-jet energy barrier. The low
jet and pointwise envelope constants can be shared across all slices. -/
theorem repo_actual_six_energy_slope
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (U : ℝ → L2Cylinder p q E) (t : ℝ)
    (hU : HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (hue : (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ 6 → (⇑(W β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hD : ∀ β, β.length ≤ 6 → ∃ hG : MemLp (cylinderJet ax β
      (repoTransportSource hr i f A (U t))) 2 volume,
      HasDerivAt (W β) (-repoKernelCLM hr i hp hq (hG.toLp _)) t)
    (M : ℝ≥0) (hM : ∀ j x, ‖cylinderJet ax [j] (fun y => f y +
      coveredKernel (Cusp.Cartesian.kernel hr i) (U t) y) x‖ ≤ M)
    {C T F : ℝ} (hC : 0 ≤ C) (hF₀ : 0 ≤ F)
    (hF₁ : ∀ α ∈ sw, ∑ j : Fin 3,
      ((K j : ℝ) * (eLpNorm (cylinderJet ax (j::α) f) 2 volume).toReal +
        C * ∑ β ∈ positiveWords (Fin 3),
          ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + (1+T))) ≤ F)
    (hEnv : ∀ j α, α.length ≤ 6 → ∀ x,
      let V := fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) (U t) y
      ‖cylinderTransportRemainder j α (A j) V x‖ ≤
        C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β V x‖)
    (hT : repoSixEnergy (fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)) W t ≤ c*T) :
    let ρ := ∑ j : Fin 3,
      ((((L₀ * K j + K₀ * L j) * (3 * M) : ℝ≥0) : ℝ)/2 +
        ((L₀*(3*M) : ℝ≥0) : ℝ)*(K j : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖))
    |deriv (repoSixEnergy (fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)) W) t| ≤
      ((L₀ : ℝ)*(∑ j : Fin 3, (K j : ℝ)*(M : ℝ)) + 2*ρ)*T +
        (Finset.card sw) * (2*K₀*F*(1+T)) := by
  classical
  intro ρ
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let ker := Cusp.Cartesian.smoothingBump 2 hr i
  let hs := repoKernel_tsupport_cell hr i hp hq
  let V := fun y => f y + coveredKernel k (U t) y
  let S := fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)
  have hVs : ContDiff ℝ ∞ (V ∘ cover3) := hfs.add
    (coveredKernel_contDiff ker.hasCompactSupport_normed ker.contDiff_normed (Lp.memLp (U t)))
  have hBm : AEStronglyMeasurable (B ∘ V) volume :=
    approximateCoeff_measurable k ker.continuous_normed ker.hasCompactSupport_normed hs f hf
      B hB.continuous (U t)
  have hAm j : AEStronglyMeasurable (A j ∘ V) volume :=
    approximateCoeff_measurable k ker.continuous_normed ker.hasCompactSupport_normed hs f hf
      (A j) (hAs j).continuous (U t)
  obtain ⟨hSK,hSc⟩ := repoSmoothedMetric_bounds hr i hp hq f hf B hB K₀ hK₀ hCo (U t)
  have hS₀ : S t = coefficientCLM (B ∘ V) hBm
      (Filter.Eventually.of_forall fun x => hK₀ (V x)) := rfl
  obtain ⟨hSum,hEach⟩ := repo_six_norms_under_barrier (fun j => W j t) (S t) hc hSc hT
  obtain ⟨S', hS, hDS⟩ := repo_metric_time_under_low_jet hr i hp hq f hf hfs A K L hA hK b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp U t hU (fun _ => (M : ℝ)) (fun _ => M.2) hM
  have hGrad (z : Point 2) (j : Fin 3) : ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ M := by
    have h := hM j (cover3 z)
    rw [cylinderJet_cover3] at h
    exact h
  have hPos β (hβ : β ∈ positiveWords (Fin 3)) : MemLp (cylinderJet ax β f) 2 volume :=
    hF β (mem_positiveWords.mp hβ).1 ((mem_positiveWords.mp hβ).2.trans (by decide))
  have hRes (α : List (Fin 3)) (hα : α ∈ sw) :
      ∃ R : L2Cylinder p q E, ‖R‖ ≤ F ∧ HasDerivAt (W α)
        (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
          (Filter.Eventually.of_forall fun x => hK j (V x))
          (repoDerivativeCLM hr i hp hq (ax j) (W α t)))) + R) t := by
    have ha := StripNorm.mem_words.mp hα
    let hFj (j : Fin 3) := hF (j::α) (by simp) (by simpa using Nat.succ_le_succ ha)
    obtain ⟨hR,hRn⟩ := repo_residual_sum_under_barrier hr i hp hq f u hfs hu (U t) hue
      (fun β => W β t) hW hEach hPos V rfl hVs A hAs hAm K hK α hFj hC (fun j => hEnv j α ha)
    obtain ⟨hG,hWG⟩ := hD α ha
    exact ⟨_, hRn.trans (by simpa only [Lp.norm_toLp] using hF₁ α hα),
      repo_balanced_actual_jet_derivative hr i hp hq f u hfs hu (U t) hue α W t
        (fun β hβ => hW β (hβ.trans ha)) V rfl hVs A hAs hAm K hK hFj hR hG hWG⟩
  have hRes' (α : List (Fin 3)) :
      ∃ R : L2Cylinder p q E, α ∈ sw → ‖R‖ ≤ F ∧ HasDerivAt (W α)
        (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
          (Filter.Eventually.of_forall fun x => hK j (V x))
          (repoDerivativeCLM hr i hp hq (ax j) (W α t)))) + R) t := by
    by_cases hm : α ∈ sw
    · obtain ⟨R,hN,hJ⟩ := hRes α hm
      exact ⟨R,fun _ => ⟨hN,hJ⟩⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose R hR using hRes'
  have hSActual : HasDerivAt S S' t := hS
  have hE := repo_weighted_jet_sum_estimate hr i hp hq V (hVs.of_le (by simp)) B A hB
    (fun j => (hAs j).of_le (by simp)) hBm hAm hK₀ hL₀ K L hK hA hGrad
    (fun x => hBS (V x)) (fun j x => hBA j (V x)) sw W R hSActual hS₀
    (fun j hj => (hR j hj).2) hc hF₀ hSc hDS hSK (fun j hj => (hR j hj).1) hT
  change |deriv (repoSixEnergy S W) t| ≤ _ at hE
  refine hE.trans (add_le_add_right (mul_le_mul_of_nonneg_left hSum ?_) _)
  have hrho : 0 ≤ ρ := Finset.sum_nonneg (fun j _ => add_nonneg (by positivity) (by positivity))
  have htime : 0 ≤ (L₀ : ℝ) * ∑ j : Fin 3, (K j : ℝ) * (M : ℝ) :=
    mul_nonneg L₀.2 (Finset.sum_nonneg fun j _ => mul_nonneg (K j).2 M.2)
  exact add_nonneg htime (mul_nonneg (by norm_num) hrho)

def repoOrderEnergy (m : ℕ)
    (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ) : ℝ :=
  ∑ β ∈ StripNorm.words (Fin 3) m, ⟪S t (W β t),W β t⟫_ℝ

/-- Actual order-m weighted slope, retaining the square-root norm
factor in the source pairing. -/
theorem repo_actual_high_energy_sqrt_slope
    (m : ℕ)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → β.length ≤ m+1 → MemLp (cylinderJet ax β f) 2 volume)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (U : ℝ → L2Cylinder p q E) (t : ℝ)
    (hU : HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (hue : (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hD : ∀ β, β.length ≤ m → ∃ hG : MemLp (cylinderJet ax β
      (repoTransportSource hr i f A (U t))) 2 volume,
      HasDerivAt (W β) (-repoKernelCLM hr i hp hq (hG.toLp _)) t)
    (M : ℝ≥0) (hM : ∀ j x, ‖cylinderJet ax [j] (fun y => f y +
      coveredKernel (Cusp.Cartesian.kernel hr i) (U t) y) x‖ ≤ M)
    {C T F : ℝ} (hC : 0 ≤ C) (hF₀ : 0 ≤ F)
    (hF₁ : ∀ α ∈ (StripNorm.words (Fin 3) m), ∑ j : Fin 3,
      ((K j : ℝ) * (eLpNorm (cylinderJet ax (j::α) f) 2 volume).toReal +
        C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []),
          ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + (Real.sqrt T))) ≤ F)
    (hEnv : ∀ j α, α.length ≤ m → ∀ x,
      let V := fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) (U t) y
      ‖cylinderTransportRemainder j α (A j) V x‖ ≤
        C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β V x‖)
    (hT : repoOrderEnergy m (fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)) W t ≤ c*T) :
    let ρ := ∑ j : Fin 3,
      ((((L₀ * K j + K₀ * L j) * (3 * M) : ℝ≥0) : ℝ)/2 +
        ((L₀*(3*M) : ℝ≥0) : ℝ)*(K j : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖))
    |deriv (repoOrderEnergy m (fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)) W) t| ≤
      ((L₀ : ℝ)*(∑ j : Fin 3, (K j : ℝ)*(M : ℝ)) + 2*ρ)*T +
        (Finset.card (StripNorm.words (Fin 3) m)) * (2*K₀*F*(Real.sqrt T)) := by
  classical
  intro ρ
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let ker := Cusp.Cartesian.smoothingBump 2 hr i
  let hs := repoKernel_tsupport_cell hr i hp hq
  let V := fun y => f y + coveredKernel k (U t) y
  let S := fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)
  have hVs : ContDiff ℝ ∞ (V ∘ cover3) := hfs.add
    (coveredKernel_contDiff ker.hasCompactSupport_normed ker.contDiff_normed (Lp.memLp (U t)))
  have hBm : AEStronglyMeasurable (B ∘ V) volume :=
    approximateCoeff_measurable k ker.continuous_normed ker.hasCompactSupport_normed hs f hf
      B hB.continuous (U t)
  have hAm j : AEStronglyMeasurable (A j ∘ V) volume :=
    approximateCoeff_measurable k ker.continuous_normed ker.hasCompactSupport_normed hs f hf
      (A j) (hAs j).continuous (U t)
  obtain ⟨hSK,hSc⟩ := repoSmoothedMetric_bounds hr i hp hq f hf B hB K₀ hK₀ hCo (U t)
  have hS₀ : S t = coefficientCLM (B ∘ V) hBm
      (Filter.Eventually.of_forall fun x => hK₀ (V x)) := rfl
  let ws := StripNorm.words (Fin 3) m
  have hSum : (∑ β ∈ ws, ‖W β t‖^2) ≤ T := by
    apply le_of_mul_le_mul_left _ hc
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun β _ => hSc (W β t))).trans hT
  have hEach (β : List (Fin 3)) (hβ : β.length ≤ m) : ‖W β t‖ ≤ Real.sqrt T := by
    have hsq := (Finset.single_le_sum (f := fun β => ‖W β t‖^2) (fun _ _ => sq_nonneg _)
      (StripNorm.mem_words.mpr hβ)).trans hSum
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hsq)).2 hsq
  obtain ⟨S', hS, hDS⟩ := repo_metric_time_under_low_jet hr i hp hq f hf hfs A K L hA hK b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp U t hU (fun _ => (M : ℝ)) (fun _ => M.2) hM
  have hGrad (z : Point 2) (j : Fin 3) : ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ M := by
    have h := hM j (cover3 z)
    rw [cylinderJet_cover3] at h
    exact h
  have hPos β (hβ : β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ [])) : MemLp (cylinderJet ax β f) 2 volume :=
    hF β (Finset.mem_filter.mp hβ).2 (Nat.le_succ_of_le (StripNorm.mem_words.mp (Finset.mem_filter.mp hβ).1))
  have hRes (α : List (Fin 3)) (hα : α ∈ (StripNorm.words (Fin 3) m)) :
      ∃ R : L2Cylinder p q E, ‖R‖ ≤ F ∧ HasDerivAt (W α)
        (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
          (Filter.Eventually.of_forall fun x => hK j (V x))
          (repoDerivativeCLM hr i hp hq (ax j) (W α t)))) + R) t := by
    have ha := StripNorm.mem_words.mp hα
    let hFj (j : Fin 3) := hF (j::α) (by simp) (by simpa using Nat.succ_le_succ ha)
    obtain ⟨hR,hRn⟩ := repo_residual_sum_under_norm_bound m hr i hp hq f u hfs hu (U t) hue
      (fun β => W β t) hW hEach hPos V rfl hVs A hAs hAm K hK α hFj hC (fun j => hEnv j α ha)
    obtain ⟨hG,hWG⟩ := hD α ha
    exact ⟨_, hRn.trans (by simpa only [Lp.norm_toLp] using hF₁ α hα),
      repo_balanced_actual_jet_derivative hr i hp hq f u hfs hu (U t) hue α W t
        (fun β hβ => hW β (hβ.trans ha)) V rfl hVs A hAs hAm K hK hFj hR hG hWG⟩
  have hRes' (α : List (Fin 3)) :
      ∃ R : L2Cylinder p q E, α ∈ (StripNorm.words (Fin 3) m) → ‖R‖ ≤ F ∧ HasDerivAt (W α)
        (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
          (Filter.Eventually.of_forall fun x => hK j (V x))
          (repoDerivativeCLM hr i hp hq (ax j) (W α t)))) + R) t := by
    by_cases hm : α ∈ (StripNorm.words (Fin 3) m)
    · obtain ⟨R,hN,hJ⟩ := hRes α hm
      exact ⟨R,fun _ => ⟨hN,hJ⟩⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose R hR using hRes'
  have hSActual : HasDerivAt S S' t := hS
  have hE := repo_weighted_jet_sum_sqrt_estimate hr i hp hq V (hVs.of_le (by simp)) B A hB
    (fun j => (hAs j).of_le (by simp)) hBm hAm hK₀ hL₀ K L hK hA hGrad
    (fun x => hBS (V x)) (fun j x => hBA j (V x)) (StripNorm.words (Fin 3) m) W R hSActual hS₀
    (fun j hj => (hR j hj).2) hc hF₀ hSc hDS hSK (fun j hj => (hR j hj).1) hT
  change |deriv (repoOrderEnergy m S W) t| ≤ _ at hE
  refine hE.trans (add_le_add_right (mul_le_mul_of_nonneg_left hSum ?_) _)
  have hrho : 0 ≤ ρ := Finset.sum_nonneg (fun j _ => add_nonneg (by positivity) (by positivity))
  have htime : 0 ≤ (L₀ : ℝ) * ∑ j : Fin 3, (K j : ℝ) * (M : ℝ) :=
    mul_nonneg L₀.2 (Finset.sum_nonneg fun j _ => mul_nonneg (K j).2 M.2)
  exact add_nonneg htime (mul_nonneg (by norm_num) hrho)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_six_energy_slope

#print axioms Cusp.LocalConstruction.repo_actual_high_energy_sqrt_slope
