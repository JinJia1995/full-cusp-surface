import FriedrichsRepoActualSlope
import FriedrichsRepoUniformEnvelope
import FriedrichsSqrtAffine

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

/-- Uniform tame energy slope of any higher order; all constants are
chosen before the high energy bound at an individual sample. -/
theorem repo_uniform_high_energy_slope
    (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hml : m ≤ 2*ℓ)
    (r : S → ℝ) (hr : ∀ s, 0 < r s) (i : S → ℕ)
    (hp : ∀ s, r s ≤ p/2) (hq : ∀ s, r s ≤ q/2)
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
    (U : S → ℝ → L2Cylinder p q E) (t : S → ℝ)
    (hU : ∀ s, HasDerivAt (U s)
      (repoApproximateRhs (hr s) (i s) (hp s) (hq s) f hf A K L hA hK b (U s (t s))) (t s))
    (u : S → Cylinder3 p q → E) (hu : ∀ s, ContDiff ℝ ∞ (u s ∘ cover3))
    (hue : ∀ s, (⇑(U s (t s)) : Cylinder3 p q → E) =ᵐ[volume] u s)
    (W : S → List (Fin 3) → ℝ → L2Cylinder p q E)
    (hW : ∀ s β, β.length ≤ m → (⇑(W s β (t s)) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax β (u s))
    (hD : ∀ s β, β.length ≤ m → ∃ hG : MemLp (cylinderJet ax β
      (repoTransportSource (hr s) (i s) f A (U s (t s)))) 2 volume,
      HasDerivAt (W s β) (-repoKernelCLM (hr s) (i s) (hp s) (hq s) (hG.toLp _)) (t s))
    (M : ℝ≥0) (hLow : ∀ s (β : List (Fin 3)), β.length ≤ ℓ → ∀ x,
      ‖cylinderJet ax β (fun y => f y +
        coveredKernel (Cusp.Cartesian.kernel (hr s) (i s)) (U s (t s)) y) x‖ ≤ M)
    (T : S → ℝ) (hT₀ : ∀ s, 0 ≤ T s)
    (hT : ∀ s, repoOrderEnergy m (fun τ =>
        repoSmoothedMetric (hr s) (i s) (hp s) (hq s) f hf B hB K₀ hK₀ (U s τ))
      (W s) (t s) ≤ c*(T s)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, |deriv (repoOrderEnergy m (fun τ =>
        repoSmoothedMetric (hr s) (i s) (hp s) (hq s) f hf B hB K₀ hK₀ (U s τ))
        (W s)) (t s)| ≤ D*(1+T s) := by
  classical
  let V := fun s x => f x + coveredKernel (Cusp.Cartesian.kernel (hr s) (i s)) (U s (t s)) x
  have hVs s : ContDiff ℝ ∞ (V s ∘ cover3) := hfs.add (coveredKernel_contDiff
    (Cusp.Cartesian.smoothingBump 2 (hr s) (i s)).hasCompactSupport_normed
    (Cusp.Cartesian.smoothingBump 2 (hr s) (i s)).contDiff_normed (Lp.memLp (U s (t s))))
  have hRange s x : V s x ∈ Metric.closedBall (0 : E) M := by
    have hh : cylinderJet ax [] (V s) x = V s x := congrArg (V s) (cover3_cylinderSection x)
    rw [Metric.mem_closedBall, dist_zero_right, ← hh]
    exact hLow s [] (by simp) x
  obtain ⟨C,hC,hEnv⟩ := cylinder_remainder_pointwise_tame_all ℓ m hm hℓ hml V hVs A hAs
    (Metric.closedBall (0 : E) M) (isCompact_closedBall _ _) hRange M hLow
  let sw := StripNorm.words (Fin 3) m
  let pw := sw.filter fun β => β ≠ []
  let P := fun β : List (Fin 3) => (eLpNorm (cylinderJet ax β f) 2 volume).toReal
  let Fα := fun α : List (Fin 3) => ∑ j : Fin 3,
      ((K j : ℝ) * (eLpNorm (cylinderJet ax (j::α) f) 2 volume).toReal +
        C * ∑ β ∈ pw,
          (P β + 1))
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
  let a := (L₀ : ℝ)*(∑ j : Fin 3, (K j : ℝ)*(M : ℝ)) + 2*ρ
  let d := (Finset.card sw : ℝ) * (2*K₀*F)
  have hρ : 0 ≤ ρ := Finset.sum_nonneg (fun j _ => add_nonneg (by positivity) (by positivity))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨a+2*d,by positivity,fun s => ?_⟩
  let Q := Real.sqrt (T s)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hFG (α : List (Fin 3)) (hα : α ∈ sw) :
      (∑ j : Fin 3, ((K j : ℝ) * P (j::α) + C * ∑ β ∈ pw, (P β + Q))) ≤ F*(1+Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hF₁ α hα) (by positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    change (K j : ℝ)*P (j::α) + C * (∑ β ∈ pw, (P β + Q)) ≤
      ((K j : ℝ)*P (j::α) + C * (∑ β ∈ pw, (P β + 1))) * (1+Q)
    rw [add_mul, mul_assoc C,Finset.sum_mul]
    apply add_le_add
    · exact le_mul_of_one_le_right (mul_nonneg (K j).2 ENNReal.toReal_nonneg) (by linarith)
    · apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum (fun β _ => by nlinarith only [hQ, mul_nonneg (show 0 ≤ P β from ENNReal.toReal_nonneg) hQ])
  have H := repo_actual_high_energy_sqrt_slope m (hr s) (i s) (hp s) (hq s)
    f hf hfs hF A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA
    (U s) (t s) (hU s) (u s) (hu s) (hue s) (W s) (hW s) (hD s)
    M (fun j => hLow s [j] (by simpa using hℓ)) hC
    (mul_nonneg hF₀ (by positivity : 0 ≤ 1+Q)) hFG
    (fun j α ha x => hEnv j α ha s x) (hT s)
  apply H.trans
  calc
    _ = a*T s + d*(1+Real.sqrt (T s))*Real.sqrt (T s) := by
      dsimp only [d,Q]
      ring
    _ ≤ (a+2*d)*(1+T s) := by
      simpa using sqrt_energy_affine ha hd (le_refl (0 : ℝ)) (hT₀ s)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_uniform_high_energy_slope
