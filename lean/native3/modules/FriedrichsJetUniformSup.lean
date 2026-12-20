import FriedrichsCylinderEmbedding
import FriedrichsJetConvergence

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain Set Filter
open scoped ContDiff InnerProductSpace Topology
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderJet_sup_difference :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) → ContDiff ℝ ∞ (v ∘ cover3) →
      ∀ (α : List (Fin 3)) (U V : List (Fin 3) → L2Cylinder p q E) (M : ℝ), 0 ≤ M →
      (∀ β, β.length ≤ 2 → (⇑(U (α++β)) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (α++β) u) →
      (∀ β, β.length ≤ 2 → (⇑(V (α++β)) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (α++β) v) →
      (∀ β, β.length ≤ 2 → ‖U (α++β) - V (α++β)‖ ≤ M) →
      ∀ x, ‖cylinderJet ax α u x - cylinderJet ax α v x‖ ≤ C * M := by
  obtain ⟨C,hC,hE⟩ := cylinder_sup_from_two (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro u v hu hv α U V M hM hU hV hnorm x
  let J := fun β => cylinderJet ax (α++β) (u-v)
  let W := cylinderJet ax α (u-v)
  have hW : ContDiff ℝ ∞ (W ∘ cover3) := cylinderJet_comp_cover_smooth ax α (u-v) (hu.sub hv)
  have hrep (β : List (Fin 3)) (hβ : β.length ≤ 2) :
      (⇑(U (α++β) - V (α++β)) : Cylinder3 p q → E) =ᵐ[volume] J β := by
    refine (Lp.coeFn_sub _ _).trans (((hU β hβ).sub (hV β hβ)).trans ?_)
    exact EventuallyEq.of_eq (cylinderJet_sub ax (α++β) hu hv).symm
  have hL β hβ := (Lp.memLp (U (α++β) - V (α++β))).ae_eq (hrep β hβ)
  have hbox (β : List (Fin 3)) (_ : β.length ≤ 2) (z : Point 2) :
      mixed ax β (W ∘ cover3) z = J β (cover3 z) := by
    rw [← cylinderJet_cover3, show cylinderJet ax β W
      = cylinderJet ax (α++β) (u-v) from cylinderJet_append ax α β (u-v)]
  have hQ (β : List (Fin 3)) (hβ : β.length ≤ 2) : (∫ y, ‖J β y‖^2) ≤ M^2 := by
    have he : (∫ y, ‖J β y‖^2) = ‖U (α++β) - V (α++β)‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrep β hβ] with y hy
      rw [hy,real_inner_self_eq_norm_sq]
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm β hβ) 2
  have h := hE (W ∘ cover3) hW J (M^2) hL hbox hQ (cylinderSection x)
  rw [Real.sqrt_sq hM] at h
  simpa only [Function.comp_apply,cover3_cylinderSection,W,cylinderJet_sub ax α hu hv,Pi.sub_apply] using h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Spatial pointwise convergence, uniform in both the whole cylinder
and the common interval. Two surplus strong jet orders suffice. -/
theorem cylinderJet_uniform_sup_limit {X : Type*} (s : Set X) (α : List (Fin 3))
    (u : ℕ → X → Cylinder3 p q → E)
    (J : ℕ → X → List (Fin 3) → L2Cylinder p q E)
    (hU : ∀ n t, t ∈ s → ContDiff ℝ ∞ (u n t ∘ cover3))
    (hJ : ∀ n t, t ∈ s → ∀ β, β.length ≤ 2 →
      (⇑(J n t (α++β)) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (α++β) (u n t))
    (hL : ∀ β, β.length ≤ 2 → ∃ L : X → L2Cylinder p q E,
      TendstoUniformlyOn (fun n t => J n t (α++β)) L atTop s) :
    ∃ L : X × Cylinder3 p q → E,
      TendstoUniformlyOn (fun n (z : X × Cylinder3 p q) => cylinderJet ax α (u n z.1) z.2)
        L atTop (s ×ˢ univ) := by
  obtain ⟨C,hC,hbound⟩ := cylinderJet_sup_difference (p := p) (q := q) (E := E)
  choose L₀ hL₀ using hL
  let LV (β : List (Fin 3)) : X → L2Cylinder p q E := fun t =>
    if hβ : β.length ≤ 2 then L₀ β hβ t else 0
  let f := fun n (z : X × Cylinder3 p q) => cylinderJet ax α (u n z.1) z.2
  have hCauchy : UniformCauchySeqOn f atTop (s ×ˢ univ) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let δ := ε/(C+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ β ∈ StripNorm.words (Fin 3) 2, ∀ t ∈ s,
        dist (LV β t) (J n t (α++β)) < δ/2 := by
      refine (StripNorm.words (Fin 3) 2).eventually_all.mpr (fun β hβ => ?_)
      have hl := StripNorm.mem_words.mp hβ
      simpa only [LV,dif_pos hl] using
        (Metric.tendstoUniformlyOn_iff.mp (hL₀ β hl)) (δ/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hfin
    refine ⟨N,fun n hn m hm z hz => ?_⟩
    have hδ' (β : List (Fin 3)) (hβ : β.length ≤ 2) :
        ‖J n z.1 (α++β) - J m z.1 (α++β)‖ ≤ δ := by
      have h₁ := hN n hn β (StripNorm.mem_words.mpr hβ) z.1 hz.1
      have h₂ := hN m hm β (StripNorm.mem_words.mpr hβ) z.1 hz.1
      rw [dist_comm,dist_eq_norm] at h₁
      rw [dist_eq_norm] at h₂
      let a := J n z.1 (α++β)
      let b := J m z.1 (α++β)
      let c := LV β z.1
      change ‖a-c‖ < δ/2 at h₁
      change ‖c-b‖ < δ/2 at h₂
      change ‖a-b‖ ≤ δ
      rw [show a-b = (a-c)+(c-b) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    exact (hbound (u n z.1) (u m z.1) (hU n _ hz.1) (hU m _ hz.1) α (J n z.1) (J m z.1)
      δ hδ.le (hJ n _ hz.1) (hJ m _ hz.1) hδ' z.2).trans_lt (by
        dsimp [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < C+1)]; nlinarith)
  classical
  let L : X × Cylinder3 p q → E := fun t =>
    if ht : t ∈ s ×ˢ univ then Classical.choose (cauchySeq_tendsto_of_complete
      (by simpa only [CauchySeq, Function.comp_apply] using hCauchy.cauchy_map ht)) else 0
  refine ⟨L,hCauchy.tendstoUniformlyOn_of_tendsto (fun t ht => ?_)⟩
  simpa only [L,dif_pos ht] using Classical.choose_spec (cauchySeq_tendsto_of_complete
    (by simpa only [CauchySeq, Function.comp_apply] using hCauchy.cauchy_map ht :
      CauchySeq (fun n => f n t)))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_uniform_sup_limit
