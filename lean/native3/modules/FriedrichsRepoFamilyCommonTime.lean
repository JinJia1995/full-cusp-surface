import FriedrichsRepoUniformSlope
import FriedrichsRepoClippedFlow
import FriedrichsRepoEnergyPath
import FriedrichsRepoSixJets
import FriedrichsCommonPrefix

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)] [ProperSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6

/-- Common lifetime of the actual Friedrichs ODEs, not just clipped
trajectories. The index family may include all admissible radii. -/
theorem repo_approximate_family_common_time
    {S : Type*} (r : S → ℝ) (hr : ∀ s, 0 < r s) (i : S → ℕ)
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
    (u₀ : S → Cylinder3 p q → E) (hu₀ : ∀ s, ContDiff ℝ ∞ (u₀ s ∘ cover3))
    (hJ₀ : ∀ s α, α.length ≤ 6 → MemLp (cylinderJet ax α (u₀ s)) 2 volume)
    (v₀ : S → L2Cylinder p q E) (hv₀ : ∀ s, (⇑(v₀ s) : Cylinder3 p q → E) =ᵐ[volume] u₀ s)
    {T : ℝ} (hT₀ : 0 ≤ T) (e₀ : ℝ)
    (hInit : ∀ s, (K₀ : ℝ) * ∑ α ∈ sw, (eLpNorm (cylinderJet ax α (u₀ s)) 2 volume).toReal ^ 2 ≤ e₀)
    (hGap : e₀ < c*T) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ U : S → ℝ → L2Cylinder p q E,
      ∀ s, U s 0 = v₀ s ∧
      ∀ t ∈ Ioo (-τ) τ, ‖U s t‖ ≤ 1+T ∧
        HasDerivAt (U s) (repoApproximateRhs (hr s) (i s) (hp s) (hq s) f hf A K L hA hK b (U s t)) t ∧
        ∃ v : Cylinder3 p q → E, ContDiff ℝ ∞ (v ∘ cover3) ∧
          (⇑(U s t) : Cylinder3 p q → E) =ᵐ[volume] v ∧
          ∃ J : List (Fin 3) → L2Cylinder p q E,
            (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β v) ∧
            (∑ β ∈ sw, ‖J β‖^2) ≤ T := by
  classical
  let R := 2+T
  have hR : 0 < R := by dsimp [R]; linarith
  have hRstrict : 1+T < R := by dsimp [R]; linarith
  have hKc (s : S) : c ≤ (K₀ : ℝ) ∨ v₀ s = 0 := by
    by_cases hz : v₀ s = 0
    · exact Or.inr hz
    · left
      have hex : ∃ x : Cylinder3 p q, v₀ s x ≠ 0 := by
        by_contra! hzero
        apply hz
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero E 2 (volume : Measure (Cylinder3 p q))] with x hx
        exact (hzero x).trans hx.symm
      obtain ⟨x,hx⟩ := hex
      have hn : 0 < ‖v₀ s x‖ := norm_pos_iff.mpr hx
      have h := (hCo (0 : E) (v₀ s x)).trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((B 0).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hK₀ 0) hn.le)) hn.le))
      exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using h : c * ‖v₀ s x‖^2 ≤ (K₀ : ℝ)*‖v₀ s x‖^2)
        (sq_pos_of_pos hn)
  have hInitNorm (s : S) : ‖v₀ s‖^2 ≤ T := by
    rcases hKc s with h | h
    · have he₀ : (hJ₀ s [] (by simp)).toLp (cylinderJet ax [] (u₀ s)) = v₀ s := by
        apply Lp.ext
        filter_upwards [(hJ₀ s [] (by simp)).coeFn_toLp,hv₀ s] with x h₁ h₂
        rw [h₁,h₂]
        exact congrArg (u₀ s) (cover3_cylinderSection x)
      have hs : ‖v₀ s‖^2 ≤ ∑ α ∈ sw, (eLpNorm (cylinderJet ax α (u₀ s)) 2 volume).toReal ^ 2 := by
        rw [← he₀, Lp.norm_toLp]
        have hempty : ([] : List (Fin 3)) ∈ sw := StripNorm.mem_words.mpr (by simp)
        exact Finset.single_le_sum (f := fun α => (eLpNorm (cylinderJet ax α (u₀ s)) 2 volume).toReal ^ 2) (fun α _ => sq_nonneg _) hempty
      have hz := (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v₀ s‖)).trans
        ((mul_le_mul_of_nonneg_left hs K₀.2).trans ((hInit s).trans hGap.le))
      exact le_of_mul_le_mul_left hz hc
    · simpa [h] using hT₀
  have hInitR (s : S) : ‖v₀ s‖ < R := by
    dsimp [R]
    nlinarith [sq_nonneg (‖v₀ s‖-1), hInitNorm s]
  choose U hU₀ hUc hU using fun s =>
    repo_clipped_flow_on_window (hr s) (i s) (hp s) (hq s) f hf A K L hA hK b (v₀ s) hR
      (show 0 < (1 : ℝ) by norm_num)
  let P := {v : S × ℝ // 0 < v.2 ∧ v.2 ≤ 1 ∧ ∀ t ∈ Ioo (-v.2) v.2, ‖U v.1 t‖ < R}
  let sP := fun d : P => d.1.1
  let aP := fun d : P => d.1.2
  have hActual (d : P) (t : ℝ) (ht : t ∈ Ioo (-aP d) (aP d)) :
      HasDerivAt (U (sP d)) (repoApproximateRhs (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d))
        f hf A K L hA hK b (U (sP d) t)) t := by
    have ha : aP d ≤ 1 := d.2.2.1
    exact hU (sP d) t ⟨by linarith [ht.1], ht.2.trans_le ha⟩ (d.2.2.2 t ht).le
  have hQs (d : P) := repoApproximateRhs_six_jets (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d))
    f hf A K L hA hK b hfs hAs hb (Ioo (-aP d) (aP d)) isOpen_Ioo (convex_Ioo _ _)
    (show (0 : ℝ) ∈ Ioo (-aP d) (aP d) from ⟨neg_lt_zero.mpr d.2.1,d.2.1⟩)
    (U (sP d)) (hActual d) (u₀ (sP d)) (hu₀ (sP d)) (by rw [hU₀]; exact hv₀ (sP d)) (hJ₀ (sP d)) hF Bf hFb
  choose Q hQ₀ hQ using hQs
  let W (d : P) (β : List (Fin 3)) (t : ℝ) : L2Cylinder p q E :=
    if hβ : β.length ≤ 6 then (hJ₀ (sP d) β hβ).toLp (cylinderJet ax β (u₀ (sP d))) -
      repoMixedKernelCLM (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d)) β (Q d t) else 0
  let v (d : P) (t : ℝ) (x : Cylinder3 p q) :=
    u₀ (sP d) x - coveredKernel (Cusp.Cartesian.kernel (hr (sP d)) (i (sP d))) (Q d t) x
  let M (d : P) (t : ℝ) := repoSmoothedMetric (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d))
    f hf B hB K₀ hK₀ (U (sP d) t)
  let Energy (d : P) := repoSixEnergy (M d) (W d)
  have hW (d : P) (t : ℝ) (ht : t ∈ Ioo (-aP d) (aP d)) (β : List (Fin 3)) (hβ : β.length ≤ 6) :
      (⇑(W d β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (v d t) := by
    simpa only [W, dif_pos hβ, v] using ((hQ d t ht).2 β hβ).2.1
  have hDW (d : P) (t : ℝ) (ht : t ∈ Ioo (-aP d) (aP d)) (β : List (Fin 3)) (hβ : β.length ≤ 6) :
      ∃ hG : MemLp (cylinderJet ax β (repoTransportSource (hr (sP d)) (i (sP d)) f A (U (sP d) t))) 2 volume,
        HasDerivAt (W d β)
          (-repoKernelCLM (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d)) (hG.toLp _)) t := by
    refine ⟨repoTransportSource_memLp_of_proper (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d))
      f hfs hF Bf hFb A hAs (fun j => (K j : ℝ)) hK (U (sP d) t) β hβ, ?_⟩
    simpa only [W, dif_pos hβ] using ((hQ d t ht).2 β hβ).2.2
  let Samples := {v : P × ℝ // v.2 ∈ Ioo (-aP v.1) (aP v.1) ∧ Energy v.1 v.2 ≤ c*T}
  let ds := fun j : Samples => j.1.1
  let ts := fun j : Samples => j.1.2
  obtain ⟨D,hD,hSlope⟩ := repo_uniform_six_energy_slopes (fun j => r (sP (ds j)))
    (fun j => hr (sP (ds j))) (fun j => i (sP (ds j))) (fun j => hp (sP (ds j)))
    (fun j => hq (sP (ds j))) f hf hfs hF Bf hBf hFb A K L hA hK hAs b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA (fun j => U (sP (ds j))) ts
    (fun j => hActual (ds j) (ts j) j.2.1) (fun j => v (ds j) (ts j))
    (fun j => ((hQ (ds j) (ts j) j.2.1).2 [] (by simp)).1)
    (fun j => (hQ (ds j) (ts j) j.2.1).1) (fun j => W (ds j))
    (fun j => hW (ds j) (ts j) j.2.1) (fun j => hDW (ds j) (ts j) j.2.1)
    hT₀ (fun j => j.2.2)
  have hpre (d : P) : Energy d 0 ≤ e₀ ∧
      (∀ t ∈ Ioo (-aP d) (aP d), DifferentiableAt ℝ (Energy d) t) ∧
      (∀ t ∈ Ioo (-aP d) (aP d), Energy d t < c*T → |deriv (Energy d) t| ≤ D) ∧
      (∀ t ∈ Ioo (-aP d) (aP d), Energy d t < c*T → ‖U (sP d) t‖ ≤ 1+T) := by
    have hMB (t : ℝ) := repoSmoothedMetric_bounds (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d))
      f hf B hB K₀ hK₀ hCo (U (sP d) t)
    refine ⟨(repo_six_energy_le_initial (M d) (W d) 0 K₀ (hMB 0).1).trans ?_, ?_, ?_, ?_⟩
    · refine le_trans (b := (K₀ : ℝ) * ∑ α ∈ sw, (eLpNorm (cylinderJet ax α (u₀ (sP d))) 2 volume).toReal ^ 2) ?_ (hInit (sP d))
      apply mul_le_mul_of_nonneg_left _ K₀.2
      apply Finset.sum_le_sum
      intro α hα
      have ha := StripNorm.mem_words.mp hα
      simp only [W, dif_pos ha, hQ₀, map_zero, sub_zero, Lp.norm_toLp]
      exact le_rfl
    · intro t ht
      exact repo_six_energy_differentiable (M d) (W d) t
        (repo_smoothed_metric_differentiableAt (hr (sP d)) (i (sP d)) (hp (sP d)) (hq (sP d)) f hf
          B hB K₀ L₀ hK₀ hL₀ B₀ hsupp (U (sP d)) t (hActual d t ht).differentiableAt)
        (fun β hb' => (Classical.choose_spec (hDW d t ht β (StripNorm.mem_words.mp hb'))).differentiableAt)
    · intro t ht hE
      exact hSlope (⟨(d,t),ht,hE.le⟩ : Samples)
    · intro t ht hE
      have hsq := (repo_six_norms_under_barrier (fun β => W d β t) (M d t)
        hc (hMB t).2 hE.le).2 [] (by simp)
      have eq : W d [] t = U (sP d) t := by
        apply Lp.ext
        filter_upwards [hW d t ht [] (by simp),(hQ d t ht).1] with x hx hy
        rw [hx,hy]
        exact congrArg (v d t) (cover3_cylinderSection x)
      rw [eq] at hsq
      nlinarith [sq_nonneg (‖U (sP d) t‖-1)]
  obtain ⟨τ,hτ,hτ₁,hτE,hRτ⟩ := common_symmetric_window_of_prefix_energy U hRstrict
    hGap hD (fun s => by rw [hU₀]; exact hInitR s) hUc
    (fun s a ha ha₁ hA => ⟨Energy ⟨(s,a),ha,ha₁,hA⟩, hpre ⟨(s,a),ha,ha₁,hA⟩⟩)
  refine ⟨τ,hτ,U,fun s => ⟨hU₀ s, fun t ht => ⟨hRτ s t ht, ?_, ?_⟩⟩⟩
  · exact hU s t ⟨by linarith [ht.1], ht.2.trans_le hτ₁⟩ ((hRτ s t ht).trans hRstrict.le)
  · let d : P := ⟨(s,τ),hτ,hτ₁,fun z hz => (hRτ s z hz).trans_lt hRstrict⟩
    have ht' : t ∈ Ioo (-aP d) (aP d) := ht
    have hpd := hpre d
    have hsmall : Energy d 0 + D * |t| < c*T :=
      (add_le_add hpd.1 (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le hD)).trans_lt hτE
    have hbar := energy_lt_barrier_on_symmetric_prefix (Energy d) hD hpd.2.1 hpd.2.2.1 t ht' hsmall
    have hCw := (repoSmoothedMetric_bounds (hr s) (i s) (hp s) (hq s)
      f hf B hB K₀ hK₀ hCo (U s t)).2
    refine ⟨v d t, ((hQ d t ht').2 [] (by simp)).1, (hQ d t ht').1,
      fun β => W d β t, hW d t ht', ?_⟩
    exact (repo_six_norms_under_barrier (fun β => W d β t) (M d t) hc hCw hbar.le).1

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_approximate_family_common_time
