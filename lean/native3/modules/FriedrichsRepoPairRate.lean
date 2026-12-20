import FriedrichsRepoPairSlope
import FriedrichsPhysicalLow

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

/-- The two-radius estimate on the actual common time interval.
The hypotheses on the slices are the conclusions of the common-time theorem. -/
theorem repo_pair_L2_rate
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
    (hF : ∀ β, β ≠ [] → β.length ≤ 2 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hBf : 0 ≤ Bf) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (T : ℝ) (hT : 0 ≤ T) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (i₁ : ℕ) (hp₁ : r₁ ≤ p/2) (hq₁ : r₁ ≤ q/2)
    (hr₂ : 0 < r₂) (i₂ : ℕ) (hp₂ : r₂ ≤ p/2) (hq₂ : r₂ ≤ q/2)
      (U V : ℝ → L2Cylinder p q E), U 0 = V 0 →
      (∀ t ∈ Ioo (-τ) τ,
        HasDerivAt U (repoApproximateRhs hr₁ i₁ hp₁ hq₁ f hf A K L hA hK b (U t)) t ∧
        HasDerivAt V (repoApproximateRhs hr₂ i₂ hp₂ hq₂ f hf A K L hA hK b (V t)) t ∧
        ∃ (u v : Cylinder3 p q → E) (J Q : List (Fin 3) → L2Cylinder p q E),
          ContDiff ℝ ∞ (u ∘ cover3) ∧ ContDiff ℝ ∞ (v ∘ cover3) ∧
          (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u ∧ (⇑(V t) : Cylinder3 p q → E) =ᵐ[volume] v ∧
          (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) ∧
          (∀ β, β.length ≤ 6 → (⇑(Q β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β v) ∧
          (∀ β, β.length ≤ 6 → ‖J β‖^2 ≤ T) ∧ (∀ β, β.length ≤ 6 → ‖Q β‖^2 ≤ T)) →
      ∀ t ∈ Ioo (-τ) τ, ‖U t-V t‖ ≤ C *
        ((Cusp.Cartesian.smoothingBump 2 hr₁ i₁).rOut + (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).rOut) := by
  classical
  obtain ⟨Cdef,hCdef,hdef⟩ := repo_uniform_frozen_defect f hf hfs hF Bf hBf hFb A K L hA hK hAs b hb T hT
  obtain ⟨Cemb,hCemb,hLow⟩ := repo_actual_state_low (p := p) (q := q) (E := E)
  obtain ⟨Cphys,hCphys,hPhys⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  let M : ℝ≥0 := ⟨Bf+Cemb*Real.sqrt T, add_nonneg hBf (mul_nonneg hCemb (Real.sqrt_nonneg T))⟩
  let N : ℝ≥0 := ⟨Bf+Cphys*Real.sqrt T, add_nonneg hBf (mul_nonneg hCphys (Real.sqrt_nonneg T))⟩
  let D := (L₀ : ℝ)*∑ j : Fin 3, (K j : ℝ)*(M : ℝ)
  let ρ := fun j : Fin 3 => ((((L₀*K j+K₀*L j)*(3*M) : ℝ≥0) : ℝ)/2)
  let l := ∑ j : Fin 3, (L j : ℝ)*(N : ℝ)
  let lam := (D+2*(∑ j, ρ j)+2*K₀*l+K₀)/c
  let η := Cdef + l*(3*(1+T))
  have hl : 0 ≤ l := Finset.sum_nonneg fun j _ => mul_nonneg (L j).2 N.2
  have hη : 0 ≤ η := add_nonneg hCdef (mul_nonneg hl (by linarith))
  have hlam : 0 ≤ lam := by
    have hD : 0 ≤ D := mul_nonneg L₀.2 (Finset.sum_nonneg fun j _ => mul_nonneg (K j).2 M.2)
    have hρ : 0 ≤ ∑ j, ρ j := Finset.sum_nonneg (fun j _ => by dsimp [ρ]; positivity)
    dsimp only [lam]
    positivity
  let CC := (K₀ : ℝ)*η^2 * τ * Real.exp (lam*τ) / c
  have hCC : 0 ≤ CC := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg K₀.2 (sq_nonneg _)) hτ.le) (Real.exp_nonneg _)) hc.le
  refine ⟨Real.sqrt CC, Real.sqrt_nonneg _, ?_⟩
  intro r₁ r₂ hr₁ i₁ hp₁ hq₁ hr₂ i₂ hp₂ hq₂ U V h₀ hsol t ht
  let a₁ := (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).rOut
  let a₂ := (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).rOut
  have ha₁ : 0 ≤ a₁ := (Cusp.Cartesian.smoothingBump 2 hr₁ i₁).rOut_pos.le
  have ha₂ : 0 ≤ a₂ := (Cusp.Cartesian.smoothingBump 2 hr₂ i₂).rOut_pos.le
  let energy := fun t => ⟪repoSmoothedMetric hr₁ i₁ hp₁ hq₁ f hf B hB K₀ hK₀ (U t) (U t-V t), U t-V t⟫_ℝ
  have hE0 : energy 0 = 0 := by simp [energy,h₀]
  have hstep (s : ℝ) (hs : s ∈ Ioo (-τ) τ) : DifferentiableAt ℝ energy s ∧
      c * ‖U s-V s‖^2 ≤ energy s ∧ |deriv energy s| ≤ lam*energy s + (K₀ : ℝ)*(η*(a₁+a₂))^2 := by
    obtain ⟨hU,hV,u,v,J,Q,hu,hv,hue,hve,hJ,hQ,hJN,hQN⟩ := hsol s hs
    have hM j := hLow hr₁ i₁ hp₁ hq₁ f u hfs hu (U s) hue J T Bf hT hJ hJN hFb [j] (by simp)
    have hN j : ∀ᵐ x ∂volume, ‖(Q [j]+b j) x‖ ≤ N := by
      filter_upwards [Lp.coeFn_add (Q [j]) (b j), hQ [j] (by simp),hb j] with x h₁ h₂ h₃
      rw [h₁,Pi.add_apply,h₂,h₃]
      have hp := hPhys v hv Q T hT hQ hQN [j] (by simp) x
      exact (norm_add_le _ _).trans ((add_le_add hp (hFb [j] (by simp) x)).trans_eq (add_comm _ _))
    have hFD := hdef hr₁ i₁ hp₁ hq₁ u hu (U s) hue J hJ hJN
    have hGD := hdef hr₂ i₂ hp₂ hq₂ v hv (V s) hve Q hQ hQN
    obtain ⟨hd,hcE,hE⟩ := repo_pair_L2_energy_slope hr₁ i₁ hp₁ hq₁ hr₂ i₂ hp₂ hq₂ f hf hfs
      A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA U V s hU hV
      u v hu hv hue hve (fun j => J [j]) (fun j => Q [j]) (fun j => hJ [j] (by simp))
      (fun j => hQ [j] (by simp)) M hM N hN hFD hGD
    have hsum (W : List (Fin 3) → L2Cylinder p q E)
        (hW : ∀ β, β.length ≤ 6 → ‖W β‖^2 ≤ T) : (∑ j : Fin 3, ‖W [j]‖) ≤ 3*(1+T) := by
      calc
        _ ≤ ∑ _ : Fin 3, (1+T) := Finset.sum_le_sum fun j _ => by
          have h := hW [j] (by simp)
          nlinarith [sq_nonneg (‖W [j]‖-1)]
        _ = _ := by simp [nsmul_eq_mul]; ring
    let err := a₁*Cdef+a₂*Cdef+l*(a₁*(∑ j : Fin 3, ‖J [j]‖)+a₂*(∑ j : Fin 3, ‖Q [j]‖))
    have herr : 0 ≤ err := by dsimp only [err]; positivity
    have he : err ≤ η*(a₁+a₂) := calc
      _ ≤ a₁*Cdef+a₂*Cdef+l*(a₁*(3*(1+T))+a₂*(3*(1+T))) := by
        dsimp only [err]
        gcongr
        · exact hsum J hJN
        · exact hsum Q hQN
      _ = _ := by dsimp [η]; ring
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ herr he 2) K₀.2
    exact ⟨hd.differentiableAt,hcE,hE.trans (add_le_add_left hh _)⟩
  have hE := squared_comparison_symmetric energy hlam
    (mul_nonneg K₀.2 (sq_nonneg (η*(a₁+a₂)))) hE0
    (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2.2) t ht
  have hsτ : |t| ≤ τ := (abs_lt.mpr ht).le
  have hExp : Real.exp (lam*|t|) ≤ Real.exp (lam*τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsτ hlam)
  have hE' : energy t ≤ (K₀ : ℝ)*(η*(a₁+a₂))^2 * τ * Real.exp (lam*τ) := by
    have hnon := mul_nonneg K₀.2 (sq_nonneg (η*(a₁+a₂)))
    exact hE.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsτ hnon) hExp (Real.exp_nonneg _)
      (mul_nonneg hnon hτ.le))
  have hN' : ‖U t-V t‖^2 ≤ CC * (a₁+a₂)^2 := by
    calc
      _ ≤ ((K₀ : ℝ)*(η*(a₁+a₂))^2 * τ * Real.exp (lam*τ))/c :=
        (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact ((hstep t ht).2.1).trans hE')
      _ = _ := by dsimp [CC]; ring
  have hsq : (Real.sqrt CC*(a₁+a₂))^2 = CC*(a₁+a₂)^2 := by
    rw [mul_pow, Real.sq_sqrt hCC]
  rw [← hsq] at hN'
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ha₁ ha₂))).mp hN'

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_pair_L2_rate
