import FriedrichsRepoActualSlope
import FriedrichsRepoUniformEnvelope

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 1800

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} {S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)] [ProperSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6

/-- Actual pointwise slopes, uniformly across any collection of
admissible times and smoothing scales under one energy barrier.
The jet identities are supplied by the actual fixed-radius ODE. -/
theorem repo_uniform_six_energy_slopes
    (r : S → ℝ) (hr : ∀ s, 0 < r s) (i : S → ℕ)
    (hp : ∀ s, r s ≤ p/2) (hq : ∀ s, r s ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hBf : 0 ≤ Bf) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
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
    (U : S → ℝ → L2Cylinder p q E) (t : S → ℝ)
    (hU : ∀ s, HasDerivAt (U s)
      (repoApproximateRhs (hr s) (i s) (hp s) (hq s) f hf A K L hA hK b (U s (t s))) (t s))
    (u : S → Cylinder3 p q → E) (hu : ∀ s, ContDiff ℝ ∞ (u s ∘ cover3))
    (hue : ∀ s, (⇑(U s (t s)) : Cylinder3 p q → E) =ᵐ[volume] u s)
    (W : S → List (Fin 3) → ℝ → L2Cylinder p q E)
    (hW : ∀ s β, β.length ≤ 6 → (⇑(W s β (t s)) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax β (u s))
    (hD : ∀ s β, β.length ≤ 6 → ∃ hG : MemLp (cylinderJet ax β
      (repoTransportSource (hr s) (i s) f A (U s (t s)))) 2 volume,
      HasDerivAt (W s β) (-repoKernelCLM (hr s) (i s) (hp s) (hq s) (hG.toLp _)) (t s))
    {T : ℝ} (hT₀ : 0 ≤ T)
    (hT : ∀ s, repoSixEnergy (fun τ =>
        repoSmoothedMetric (hr s) (i s) (hp s) (hq s) f hf B hB K₀ hK₀ (U s τ))
      (W s) (t s) ≤ c*T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, |deriv (repoSixEnergy (fun τ =>
        repoSmoothedMetric (hr s) (i s) (hp s) (hq s) f hf B hB K₀ hK₀ (U s τ))
        (W s)) (t s)| ≤ D := by
  classical
  let V := fun s x => f x + coveredKernel (Cusp.Cartesian.kernel (hr s) (i s)) (U s (t s)) x
  have hVs s : ContDiff ℝ ∞ (V s ∘ cover3) := hfs.add (coveredKernel_contDiff
    (Cusp.Cartesian.smoothingBump 2 (hr s) (i s)).hasCompactSupport_normed
    (Cusp.Cartesian.smoothingBump 2 (hr s) (i s)).contDiff_normed (Lp.memLp (U s (t s))))
  obtain ⟨Cemb,hCemb,hLow⟩ := repo_actual_state_low (p := p) (q := q) (E := E)
  let M : ℝ≥0 := ⟨Bf + Cemb * Real.sqrt T, add_nonneg hBf (mul_nonneg hCemb (Real.sqrt_nonneg T))⟩
  have hLw s β (hβ : β.length ≤ 3) x : ‖cylinderJet ax β (V s) x‖ ≤ M := by
    have hCoLp := (repoSmoothedMetric_bounds (hr s) (i s) (hp s) (hq s)
      f hf B hB K₀ hK₀ hCo (U s (t s))).2
    have hEach := (repo_six_norms_under_barrier (fun β => W s β (t s)) _ hc hCoLp (hT s)).2
    exact hLow (hr s) (i s) (hp s) (hq s) f (u s) hfs (hu s)
      (U s (t s)) (hue s) (fun β => W s β (t s)) T Bf hT₀ (hW s) hEach hFb β hβ x
  have hRange s x : V s x ∈ Metric.closedBall (0 : E) M := by
    have hh : cylinderJet ax [] (V s) x = V s x := congrArg (V s) (cover3_cylinderSection x)
    rw [Metric.mem_closedBall, dist_zero_right, ← hh]
    exact hLw s [] (by simp) x
  obtain ⟨C,hC,hEnv⟩ := cylinder_remainder_pointwise_uniform_all V hVs A hAs
    (Metric.closedBall (0 : E) M) (isCompact_closedBall _ _) hRange M hLw
  let Fα := fun α : List (Fin 3) => ∑ j : Fin 3,
      ((K j : ℝ) * (eLpNorm (cylinderJet ax (j::α) f) 2 volume).toReal +
        C * ∑ β ∈ positiveWords (Fin 3),
          ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + (1+T)))
  let F := ∑ α ∈ sw, Fα α
  have hFα α : 0 ≤ Fα α := Finset.sum_nonneg fun j _ => add_nonneg
    (mul_nonneg (K j).2 ENNReal.toReal_nonneg) (mul_nonneg hC
      (Finset.sum_nonneg fun β _ => add_nonneg ENNReal.toReal_nonneg (by linarith)))
  have hF₀ : 0 ≤ F := Finset.sum_nonneg fun α _ => hFα α
  have hF₁ α (ha : α ∈ sw) : Fα α ≤ F := Finset.single_le_sum (fun β _ => hFα β) ha
  let ρ := ∑ j : Fin 3,
      ((((L₀ * K j + K₀ * L j) * (3 * M) : ℝ≥0) : ℝ)/2 +
        ((L₀*(3*M) : ℝ≥0) : ℝ)*(K j : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖))
  let D := ((L₀ : ℝ)*(∑ j : Fin 3, (K j : ℝ)*(M : ℝ)) + 2*ρ)*T +
        (Finset.card sw) * (2*K₀*F*(1+T))
  refine ⟨max D 0, le_max_right _ _, fun s => ?_⟩
  refine (repo_actual_six_energy_slope (hr s) (i s) (hp s) (hq s)
    f hf hfs hF A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA
    (U s) (t s) (hU s) (u s) (hu s) (hue s) (W s) (hW s) (hD s)
    M (fun j => hLw s [j] (by simp)) hC hF₀ hF₁ (fun j α ha x => hEnv j α ha s x) (hT s)).trans
    (le_max_left D 0)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_uniform_six_energy_slopes
