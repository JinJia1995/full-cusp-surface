import FriedrichsOneJetEnergy
import FriedrichsExactCoefficient
import FriedrichsExactJetEnvelope

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "d" => (fun j : Option (Fin 3) => Option.elim j ((1,0) : ℝ × Point 2)
  (fun i => (0,ax i)))
local notation "X" => (Cylinder3 p q)
local notation "O" => (E →L[ℝ] E)
local notation "sw" => StripNorm.words (Fin 3) 6

/-- Six-jet energy continuity for the actual exact symmetric hyperbolic
equation. All norms above six belong to the stationary reference only. -/
theorem exact_six_energy_continuous {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (U : ℝ × X → E) (f : X → E)
    (A : Fin 3 → E → O) (B : E → O)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ 1 B)
    (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∃ M : ℝ, 0 ≤ M ∧ ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ M)
    (hg : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)))
    (hEq : ∀ z : ℝ × Point 2, z.1 ∈ I →
      let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
      directional d none g z + ∑ j, A j (g z) (directional d (some j) g z) = 0)
    (J : Set E) (hJ : IsCompact J) (hRange : ∀ t ∈ I, ∀ x, U (t,x) ∈ J)
    (hSym : ∀ y a b, ⟪B y a,b⟫_ℝ = ⟪a,B y b⟫_ℝ)
    (hSelf : ∀ j y a b, ⟪(B y).comp (A j y) a,b⟫_ℝ = ⟪a,(B y).comp (A j y) b⟫_ℝ)
    {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hCo : ∀ y a, c * ‖a‖^2 ≤ ⟪a,B y a⟫_ℝ)
    (hEn : ∀ t ∈ I, Integrable (trueSixDensity (fun x => U (t,x)-f x)) ∧
        (∫ x, trueSixDensity (fun y => U (t,y)-f y) x) ≤ T) :
    ContinuousOn (fun t => ∫ x, trueSixDensity (fun y => U (t,y)-f y) x) I := by
  let w := fun z : ℝ × X => U z - f z.2
  have hw : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => w (z.1,cover3 z.2)) :=
    hg.sub (hf.comp contDiff_snd)
  have hSlice (t : ℝ) : ContDiff ℝ ∞ ((fun x => U (t,x)) ∘ cover3) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hP,k,hk,hR⟩ := exact_forcing_square_bound (fun s : I => fun x => U (s,x)) f
    (fun s => hSlice s) hf hFb (fun β hn _ => hF β hn) A hA J hJ
    (fun s => hRange s s.property) T hT (fun s => hEn s s.property)
  obtain ⟨F,hF₀,hF₁⟩ := hFb
  obtain ⟨L,hL₀,hLow⟩ := cylinder_full_low_jet_bound (p := p) (q := q) (E := E) T F hT hF₀
  have hWS t ht x j : ‖jointJet U [j] (t,x)‖ ≤ L :=
    hLow _ f (hSlice t) hf hF₁ (hEn t ht).1 (hEn t ht).2 [j] (by simp) x
  obtain ⟨K₀,hK₀,hKB⟩ := coefficient_and_differential_bounded B hB J hJ
  choose KA hKA hKAb using fun j => coefficient_and_differential_bounded (A j) ((hA j).of_le (by simp)) J hJ
  let K₁ := ∑ j, KA j
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun j _ => hKA j
  have hAt t ht x j : ‖A j (U (t,x))‖ ≤ K₁ :=
    ((hKAb j _ (hRange t ht x)).1).trans
      (Finset.single_le_sum (f := KA) (fun i _ => hKA i) (Finset.mem_univ j))
  have hWT := exact_state_time_bound U hg A I hEq hL₀ hK₁ hAt hWS
  let C := fun j y => (B y).comp (A j y)
  have hC (j : Fin 3) : ContDiff ℝ 1 (C j) := hB.clm_comp ((hA j).of_le (by simp))
  choose KC hKC hKCb using fun j => coefficient_and_differential_bounded (C j) (hC j) J hJ
  let K₂ := ∑ j, KC j
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun j _ => hKC j
  have hKj (j : Fin 3) : KC j ≤ K₂ :=
    Finset.single_le_sum (f := KC) (fun i _ => hKC i) (Finset.mem_univ j)
  let K := K₀ + K₀*(3*K₁*L) + K₂ + K₂*L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let Bt := fun z => fderiv ℝ B (U z) (jointJetTime U [] z)
  let Cx := fun j z => fderiv ℝ (C j) (U z) (jointJet U [j] z)
  have hKb : ∀ t ∈ I, ∀ x, ‖B (U (t,x))‖ ≤ K ∧ ‖Bt (t,x)‖ ≤ K ∧
      ∀ j, ‖C j (U (t,x))‖ ≤ K ∧ ‖Cx j (t,x)‖ ≤ K := by
    intro t ht x
    have hb := hKB _ (hRange t ht x)
    have ht' := mul_le_mul_of_nonneg_left (hWT t ht x) hK₀
    have e₀ : 0 ≤ K₀*(3*K₁*L) := by positivity
    have e₂ : 0 ≤ K₂*L := by positivity
    refine ⟨hb.1.trans (by dsimp [K]; linarith),((hb.2 _).trans ht').trans
      (by dsimp [K]; linarith),fun j => ?_⟩
    have hj := hKCb j _ (hRange t ht x)
    have hj' := (hj.2 (jointJet U [j] (t,x))).trans
      (mul_le_mul (hKj j) (hWS t ht x j) (norm_nonneg _) hK₂)
    exact ⟨(hj.1.trans (hKj j)).trans (by dsimp [K]; linarith),hj'.trans (by dsimp [K]; linarith)⟩
  let M := fun t x => (k+1)*(trueSixDensity (fun y => w (t,y)) x + profileJetDensity f x)
  let T' := (k+1)*(T+∫ x, profileJetDensity f x)
  have hM (t : ℝ) (ht : t ∈ I) : Integrable (M t) ∧ (∫ x, M t x) ≤ T' := by
    refine ⟨((hEn t ht).1.add hP).const_mul _,?_⟩
    dsimp only [M,T']
    rw [integral_const_mul,integral_add (hEn t ht).1 hP]
    apply mul_le_mul_of_nonneg_left (add_le_add_right (hEn t ht).2 _) (by positivity)
  have hEach (α : List (Fin 3)) (ha : α ∈ sw) :
      ContinuousOn (fun t => ∫ x, ‖jointJet w α (t,x)‖^2) I := by
    have hb := exact_coefficient_calculus U hg B hB
    have hcx j := exact_coefficient_calculus U hg (C j) (hC j)
    refine one_jet_energy_continuous hI hIc (jointJet w α) (jointJetTime w α)
      (fun j => jointJet w (j::α)) (B ∘ U) Bt (fun j => A j ∘ U) (fun j => C j ∘ U) Cx
      (fun z => exactForcing (fun x => U (z.1,x)) f A α z.2)
      (jointJet_continuous w hw α) (jointJetTime_continuous w hw α)
      (fun j => jointJet_continuous w hw (j::α)) hb.1 hb.2.1
      (fun j => (hcx j).1) (fun j => (hcx j).2.2.1 j)
      (jointJet_hasDerivAt w hw α) hb.2.2.2.1
      (fun j => jointJet_hasSpatialDerivAt w hw α j) (fun j => (hcx j).2.2.2.2 j)
      (fun z => hSym (U z)) (fun j z => hSelf j (U z)) (fun _ _ => rfl)
      ?_ hc (fun t _ x => hCo (U (t,x))) hK hKb M hM ?_ ?_
    · intro t ht x
      have hh := (jointJet_hasDerivAt w hw α t x).unique (exact_cylinder_commuted I hI U f A hA hf hg hEq t ht x α)
      exact eq_sub_iff_add_eq.mp hh
    · intro t ht x
      have hp : 0 ≤ profileJetDensity f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hW : 0 ≤ trueSixDensity (fun y => w (t,y)) x := trueSixDensity_nonneg _ _
      have hh : ‖jointJet w α (t,x)‖^2 ≤ trueSixDensity (fun y => w (t,y)) x :=
        Finset.single_le_sum (fun β _ => sq_nonneg ‖jointJet w β (t,x)‖) ha
      exact hh.trans ((le_add_of_nonneg_right hp).trans (le_mul_of_one_le_left (add_nonneg hW hp) (by linarith)))
    · intro t ht x
      have hh := hR (⟨t,ht⟩ : I) α ha x
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith)
        (add_nonneg (trueSixDensity_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hSum : ContinuousOn (fun t => ∑ α ∈ sw, ∫ x, ‖jointJet w α (t,x)‖^2) I :=
    continuousOn_finset_sum _ hEach
  apply hSum.congr
  intro t ht
  unfold trueSixDensity
  apply integral_finset_sum
  intro α hα
  have hLp := trueSix_memLp (fun y => w (t,y))
    (contDiff_iff_contDiffAt.mpr fun y => (hw.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
    (hEn t ht).1 α (StripNorm.mem_words.mp hα)
  exact (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_six_energy_continuous
