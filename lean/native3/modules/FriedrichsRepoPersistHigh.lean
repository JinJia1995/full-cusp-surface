import FriedrichsRepoUniformHighSlope
import FriedrichsRepoEnergyPath
import FriedrichsRepoHighLow
import FriedrichsTwoSidedGronwall

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} {I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)] [ProperSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- The induction step for high regularity on an existing common
interval. The interval is not shortened at higher orders. -/
theorem repo_persist_high_jets
    (m : ℕ) (hm : 7 ≤ m)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (k : I → ℕ)
    (hp : ∀ i, r i ≤ p/2) (hq : ∀ i, r i ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → β.length ≤ m+1 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hBf : 0 ≤ Bf) (hFb : ∀ β, β.length ≤ m-3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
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
    (U : I → ℝ → L2Cylinder p q E) (u : I → ℝ → Cylinder3 p q → E)
    (W : I → List (Fin 3) → ℝ → L2Cylinder p q E)
    {τ : ℝ} (hτ : 0 < τ)
    (hU : ∀ i t, t ∈ Ioo (-τ) τ → HasDerivAt (U i)
      (repoApproximateRhs (hr i) (k i) (hp i) (hq i) f hf A K L hA hK b (U i t)) t)
    (hu : ∀ i t, t ∈ Ioo (-τ) τ → ContDiff ℝ ∞ (u i t ∘ cover3))
    (hue : ∀ i t, t ∈ Ioo (-τ) τ → (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] u i t)
    (hW : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m → (⇑(W i β t) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax β (u i t))
    (hD : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m → ∃ hG : MemLp (cylinderJet ax β
      (repoTransportSource (hr i) (k i) f A (U i t))) 2 volume,
      HasDerivAt (W i β) (-repoKernelCLM (hr i) (k i) (hp i) (hq i) (hG.toLp _)) t)
    (M : ℝ) (hM : 0 ≤ M)
    (hprev : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m-1 → ‖W i β t‖ ≤ M)
    (E₀ : ℝ) (hE₀ : 0 ≤ E₀) (hInit : ∀ i,
      (K₀ : ℝ) * (∑ β ∈ StripNorm.words (Fin 3) m, ‖W i β 0‖^2) ≤ E₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m → ‖W i β t‖ ≤ R := by
  classical
  let s := Ioo (-τ) τ
  let S := {z : I × ℝ // z.2 ∈ s}
  let V (i : I) (t : ℝ) := repoSmoothedMetric (hr i) (k i) (hp i) (hq i) f hf B hB K₀ hK₀ (U i t)
  let En (i : I) := repoOrderEnergy m (V i) (W i)
  have hBnd i t := repoSmoothedMetric_bounds (hr i) (k i) (hp i) (hq i) f hf B hB K₀ hK₀ hCo (U i t)
  have hEc (i : I) (t : ℝ) : c * (∑ β ∈ StripNorm.words (Fin 3) m, ‖W i β t‖^2) ≤ En i t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun β _ => (hBnd i t).2 (W i β t))
  have hEn (i : I) (t : ℝ) : 0 ≤ En i t :=
    (mul_nonneg hc.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (hEc i t)
  obtain ⟨C,hC,hCL⟩ := repo_actual_state_low_order (p := p) (q := q) (E := E)
  let M' : ℝ≥0 := ⟨Bf+C*M,add_nonneg hBf (mul_nonneg hC hM)⟩
  have hlow (v : S) (β : List (Fin 3)) (hβ : β.length ≤ m-3) (x : Cylinder3 p q) :
      ‖cylinderJet ax β (fun y => f y + coveredKernel
        (Cusp.Cartesian.kernel (hr v.1.1) (k v.1.1)) (U v.1.1 v.1.2) y) x‖ ≤ M' := by
    have h := hCL (hr v.1.1) (k v.1.1) (hp v.1.1) (hq v.1.1)
      f (u v.1.1 v.1.2) hfs (hu _ _ v.2) (U v.1.1 v.1.2) (hue _ _ v.2)
      (m-1) (fun β => W v.1.1 β v.1.2) M hM
      (fun β hh => hW _ _ v.2 β (by omega)) (hprev _ _ v.2) β (by omega) x
    exact h.trans (add_le_add_right (hFb _ hβ x) _)
  obtain ⟨D,hD₀,hSlope⟩ := repo_uniform_high_energy_slope (S := S) m (m-3) (by omega) (by omega) (by omega)
    (fun z => r z.1.1) (fun z => hr z.1.1) (fun z => k z.1.1)
    (fun z => hp z.1.1) (fun z => hq z.1.1) f hf hfs hF A K L hA hK hAs b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA
    (fun z => U z.1.1) (fun z => z.1.2) (fun z => hU _ _ z.2)
    (fun z => u z.1.1 z.1.2) (fun z => hu _ _ z.2) (fun z => hue _ _ z.2)
    (fun z => W z.1.1) (fun z => hW _ _ z.2) (fun z => hD _ _ z.2)
    M' hlow (fun z => En z.1.1 z.1.2/c)
    (fun z => div_nonneg (hEn _ _) hc.le)
    (fun z => le_of_eq (by change En z.1.1 z.1.2 = c*(En z.1.1 z.1.2/c); field_simp))
  let D' := D * (1+1/c)
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hSl (i : I) (t : ℝ) (ht : t ∈ s) :
      |deriv (En i) t| ≤ D'*(1+En i t) := by
    have H : |deriv (En i) t| ≤ D*(1+En i t/c) := hSlope ⟨(i,t),ht⟩
    refine H.trans ?_
    have h := div_nonneg (show 0 ≤ (1:ℝ) from zero_le_one) hc.le
    have h' := hEn i t
    calc
      _ = D*(1+En i t*(1/c)) := by ring
      _ ≤ D*((1+1/c)*(1+En i t)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [h,h']) hD₀
      _ = _ := by unfold D'; ring
  have hdiff (i : I) (t : ℝ) (ht : t ∈ s) : DifferentiableAt ℝ (En i) t :=
    repo_order_energy_differentiable m (V i) (W i) t
      (repo_smoothed_metric_differentiableAt (hr i) (k i) (hp i) (hq i) f hf
        B hB K₀ L₀ hK₀ hL₀ B₀ hsupp (U i) t (hU i t ht).differentiableAt)
      (fun β hb' => (Classical.choose_spec (hD i t ht β (StripNorm.mem_words.mp hb'))).differentiableAt)
  let Ebar := (1+E₀)*Real.exp (D'*τ)
  have hEbar : 0 ≤ Ebar := by dsimp [Ebar]; positivity
  refine ⟨Real.sqrt (Ebar/c), Real.sqrt_nonneg _,fun i t ht β hβ => ?_⟩
  have hb' : En i t ≤ Ebar := energy_uniform_two_sided hD' hτ hE₀
    ((repo_order_energy_le_initial m (V i) (W i) 0 K₀ (hBnd i 0).1).trans (hInit i)) (hdiff i) (hSl i) t ht
  have hs := (Finset.single_le_sum (f := fun β => ‖W i β t‖^2) (fun _ _ => sq_nonneg _)
    (StripNorm.mem_words.mpr hβ))
  apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hEbar hc.le)).2
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_left hs hc.le).trans (hEc i t)).trans hb'

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_persist_high_jets
