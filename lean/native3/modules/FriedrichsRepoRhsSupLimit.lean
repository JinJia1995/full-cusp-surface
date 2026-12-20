import FriedrichsTransportSup
import FriedrichsPhysicalLow
import FriedrichsRepoActualLow

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ContDiff NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem repo_approximate_point_transport_limit {X : Type*} (s : Set X)
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (F : ℝ) (hF : 0 ≤ F) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ F)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (U : ℕ → X → L2Cylinder p q E) (u : ℕ → X → Cylinder3 p q → E)
    (hU : ∀ i t, t ∈ s → ContDiff ℝ ∞ (u i t ∘ cover3))
    (hue : ∀ i t, t ∈ s → (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] u i t)
    (W : ℕ → List (Fin 3) → X → L2Cylinder p q E)
    (hW : ∀ i t, t ∈ s → ∀ β, β.length ≤ 6 →
      (⇑(W i β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (u i t))
    (T : ℝ) (hT : 0 ≤ T) (hB : ∀ i t, t ∈ s → ∀ β, β.length ≤ 6 → ‖W i β t‖^2 ≤ T)
    (P : List (Fin 3) → X × Cylinder3 p q → E)
    (hP : ∀ β, β.length ≤ 1 → TendstoUniformlyOn
      (fun i (z : X × Cylinder3 p q) => cylinderJet ax β (u i z.1) z.2) (P β) atTop (s ×ˢ univ)) :
    TendstoUniformlyOn (fun i (z : X × Cylinder3 p q) => coveredKernel (Cusp.Cartesian.kernel hr i)
      (repoTransportSource hr i f A (U i z.1)) z.2)
      (fun z => ∑ j : Fin 3, A j (f z.2 + P [] z)
        (cylinderJet ax [j] f z.2 + P [j] z)) atTop (s ×ˢ univ) := by
  classical
  let R := fun i => (Cusp.Cartesian.smoothingBump 2 hr i).rOut
  let J := fun i => Cusp.Cartesian.kernel (n := 2) hr i
  let V := fun i t x => f x + coveredKernel (J i) (U i t) x
  have hVs i t : ContDiff ℝ ∞ (V i t ∘ cover3) :=
    hf.add (coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp (U i t)))
  obtain ⟨C,hC,hVBound⟩ := repo_actual_state_low (p := p) (q := q) (E := E)
  obtain ⟨C',hC',huBound⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  let M : ℝ≥0 := ⟨F+C*Real.sqrt T,add_nonneg hF (mul_nonneg hC (Real.sqrt_nonneg _))⟩
  let M' : ℝ≥0 := ⟨C'*Real.sqrt T,mul_nonneg hC' (Real.sqrt_nonneg _)⟩
  have hM (i : ℕ) (t : X) (ht : t ∈ s) β (hβ : β.length ≤ 3) x :
      ‖cylinderJet ax β (V i t) x‖ ≤ M :=
    hVBound hr i hp hq f (u i t) hf (hU i t ht) (U i t) (hue i t ht)
      (fun β => W i β t) T F hT (hW i t ht) (hB i t ht) hFb β hβ x
  have hM' (i : ℕ) (t : X) (ht : t ∈ s) β (hβ : β.length ≤ 3) x :
      ‖cylinderJet ax β (u i t) x‖ ≤ M' :=
    huBound (u i t) (hU i t ht) (fun β => W i β t) T hT (hW i t ht) (hB i t ht) β hβ x
  let N : ℝ≥0 := ∑ j : Fin 3, ((K j)*M + (L j)*M*M)
  let Q : ℝ := ∑ j : Fin 3, ((L j : ℝ)*M+(K j : ℝ))
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun j _ => by positivity)
  let G := fun i t => repoTransportSource hr i f A (U i t)
  have hG (i : ℕ) (t : X) : G i t = pointTransport A (V i t) := rfl
  have hGerr (i : ℕ) (t : X) (ht : t ∈ s) (x : Cylinder3 p q) :
      ‖coveredKernel (J i) (G i t) x - G i t x‖ ≤ 3*(N:ℝ)*R i := by
    rw [hG]
    have hform (k : Fin 3) y : ‖cylinderJet ax [k] (pointTransport A (V i t)) y‖ ≤ N := by
      simpa only [N,NNReal.coe_sum,NNReal.coe_add,NNReal.coe_mul] using
        pointTransport_first_bound (V i t) (hVs i t) A hAs K L hK hA M
          (fun β hb => hM i t ht β (by omega)) k y
    have hGL := cylinder_lift_lipschitz_of_axis _ (pointTransport_smooth _ (hVs i t) A hAs) N hform
    simpa only [R,J,cover3_cylinderSection,NNReal.coe_mul,NNReal.coe_ofNat] using
      repoKernel_pointwise_consistency hr i (pointTransport A (V i t)) (3*N) hGL (cylinderSection x)
  have hVerr (i : ℕ) (t : X) (ht : t ∈ s) β (hβ : β.length ≤ 1) (x : Cylinder3 p q) :
      ‖cylinderJet ax β (V i t) x - (cylinderJet ax β f x + cylinderJet ax β (u i t) x)‖ ≤
        3*(M':ℝ)*R i := by
    let g := coveredKernel (J i) (U i t)
    have hg : ContDiff ℝ ∞ (g ∘ cover3) :=
      coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
        (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp (U i t))
    change ‖cylinderJet ax β (fun y => f y+g y) x - _‖ ≤ _
    rw [cylinderJet_add β f g hf hg x,add_sub_add_left_eq_sub]
    exact repo_smoothed_jet_uniform_error hr i hp hq (u i t) (hU i t ht) (U i t) (hue i t ht)
      6 (fun a => W i a t) (hW i t ht) β (by omega) M'
      (fun j y => hM' i t ht _ (by simp only [List.length_append,List.length_singleton]; omega) y) x
  have hz (v : Cylinder3 p q → E) : cylinderJet ax [] v = v :=
    funext fun x => congrArg v (cover3_cylinderSection x)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(4*(Q+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hra : Tendsto R atTop (𝓝 0) := Cusp.Cartesian.radius_tends_to_zero 2 hr
  have hr' (a : ℝ) : Tendsto (fun i => a*R i) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := a)).mul hra
  have hv : ∀ᶠ i : ℕ in atTop, ∀ β ∈ StripNorm.words (Fin 3) 1, ∀ z ∈ s ×ˢ (univ : Set (Cylinder3 p q)),
      dist (P β z) (cylinderJet ax β (u i z.1) z.2) < δ :=
    (StripNorm.words (Fin 3) 1).eventually_all.mpr
      (fun β hb => Metric.tendstoUniformlyOn_iff.mp (hP β (StripNorm.mem_words.mp hb)) δ hδ)
  filter_upwards [hv,hr' (3*(M':ℝ)) (gt_mem_nhds hδ),
    hr' (3*(N:ℝ)) (gt_mem_nhds (show 0 < ε/2 by positivity))] with i hi hir hgi z hz'
  have H (β : List (Fin 3)) (hb : β.length ≤ 1) :
      ‖cylinderJet ax β (V i z.1) z.2 - (cylinderJet ax β f z.2 + P β z)‖ ≤ 2*δ := by
    have H₁ := (hVerr i z.1 hz'.1 β hb z.2).trans_lt hir
    have H₂ := hi β (StripNorm.mem_words.mpr hb) z hz'
    rw [dist_comm,dist_eq_norm] at H₂
    let a := cylinderJet ax β (V i z.1) z.2
    let b := cylinderJet ax β f z.2 + cylinderJet ax β (u i z.1) z.2
    let c := cylinderJet ax β f z.2 + P β z
    change ‖a-b‖ < δ at H₁
    have H₃ : ‖b-c‖ < δ := by dsimp [b,c]; rwa [add_sub_add_left_eq_sub]
    change ‖a-c‖ ≤ 2*δ
    rw [show a-c = (a-b)+(b-c) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hd := transport_evaluation_difference A L K hA hK (V i z.1 z.2)
    (f z.2 + P [] z) (fun j => cylinderJet ax [j] (V i z.1) z.2)
    (fun j => cylinderJet ax [j] f z.2 + P [j] z) M (2*δ)
    (fun j => hM i z.1 hz'.1 [j] (by simp) z.2) (by simpa only [hz] using H [] (by simp))
    (fun j => H [j] (by simp))
  let a := coveredKernel (J i) (G i z.1) z.2
  let b := G i z.1 z.2
  let c := ∑ j : Fin 3, A j (f z.2 + P [] z) (cylinderJet ax [j] f z.2 + P [j] z)
  have hab : ‖a-b‖ < ε/2 := (hGerr i z.1 hz'.1 z.2).trans_lt hgi
  have hbc : ‖b-c‖ ≤ Q*(2*δ) := hd
  have hc : Q*(2*δ) ≤ ε/2 := by
    change Q*(2*(ε/(4*(Q+1)))) ≤ ε/2
    have hden : 0 < 4*(Q+1) := by positivity
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hden]
    nlinarith
  change dist c a < ε
  rw [dist_comm,dist_eq_norm,show a-c = (a-b)+(b-c) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith [hbc.trans hc])

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_approximate_point_transport_limit
