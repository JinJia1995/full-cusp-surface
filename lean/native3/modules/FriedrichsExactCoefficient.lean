import FriedrichsExactJetCalculus

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "X" => (Cylinder3 p q)

@[simp] theorem jointJet_nil (U : ℝ × X → E) (z : ℝ × X) :
    jointJet U [] z = U z := by
  unfold jointJet cylinderJet
  change U (z.1,cover3 (cylinderSection z.2)) = U z
  rw [cover3_cylinderSection]

theorem exact_coefficient_calculus {O : Type} [NormedAddCommGroup O] [NormedSpace ℝ O]
    (U : ℝ × X → E) (hU : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)))
    (F : E → O) (hF : ContDiff ℝ 1 F) :
    let Ft := fun z => fderiv ℝ F (U z) (jointJetTime U [] z)
    let Fx := fun j z => fderiv ℝ F (U z) (jointJet U [j] z)
    Continuous (F ∘ U) ∧ Continuous Ft ∧ (∀ j, Continuous (Fx j)) ∧
      (∀ t x, HasDerivAt (fun r => F (U (r,x))) (Ft (t,x)) t) ∧
      (∀ j t y, HasDerivAt (fun r : ℝ => F (U (t,cover3 (y+r • ax j)))) (Fx j (t,cover3 y)) 0) := by
  have hc : Continuous U := by
    have he : jointJet U [] = U := funext (jointJet_nil U)
    rw [← he]
    exact jointJet_continuous U hU []
  have hFc := (hF.continuous_fderiv le_rfl).comp hc
  refine ⟨hF.continuous.comp hc,hFc.clm_apply (jointJetTime_continuous U hU []),
    fun j => hFc.clm_apply (jointJet_continuous U hU [j]),?_,?_⟩
  · intro t x
    have hd : HasDerivAt (fun r => U (r,x)) (jointJetTime U [] (t,x)) t := by
      simpa only [jointJet_nil] using jointJet_hasDerivAt U hU [] t x
    exact ((hF.differentiable le_rfl (U (t,x))).hasFDerivAt).comp_hasDerivAt t hd
  · intro j t y
    have hd : HasDerivAt (fun r : ℝ => U (t,cover3 (y+r • ax j))) (jointJet U [j] (t,cover3 y)) 0 := by
      simpa only [jointJet_nil] using jointJet_hasSpatialDerivAt U hU [] j t y
    have hf : HasFDerivAt F (fderiv ℝ F (U (t,cover3 y))) (U (t,cover3 (y + (0:ℝ) • ax j))) := by
      simpa only [zero_smul,add_zero] using (hF.differentiable le_rfl (U (t,cover3 y))).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hd

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_coefficient_calculus

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "X" => (Cylinder3 p q)
local notation "d" => (fun j : Option (Fin 3) => Option.elim j ((1,0) : ℝ × Point 2)
  (fun i => (0,ax i)))

theorem exact_state_time_bound (U : ℝ × X → E)
    (hU : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)))
    (A : Fin 3 → E → E →L[ℝ] E) (I : Set ℝ)
    (hEq : ∀ z : ℝ × Point 2, z.1 ∈ I →
      let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
      directional d none g z + ∑ j, A j (g z) (directional d (some j) g z) = 0)
    {L K : ℝ} (_hL : 0 ≤ L) (hK : 0 ≤ K)
    (hA : ∀ t ∈ I, ∀ x j, ‖A j (U (t,x))‖ ≤ K)
    (hSpace : ∀ t ∈ I, ∀ x j, ‖jointJet U [j] (t,x)‖ ≤ L) :
    ∀ t ∈ I, ∀ x, ‖jointJetTime U [] (t,x)‖ ≤ 3*K*L := by
  intro t ht x
  obtain ⟨y,rfl⟩ := cover3_surjective x
  let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
  have hs (j : Fin 3) :
      directional d (some j) g (t,y) = jointJet U [j] (t,cover3 y) := by
    simpa only [jointJet,cylinderJet_cover3] using congrFun (lifted_mixed_slice g hU t [j]) y
  have he := hEq (t,y) ht
  change directional d none g (t,y) + ∑ j, A j (g (t,y)) (directional d (some j) g (t,y)) = 0 at he
  simp_rw [hs] at he
  rw [jointJetTime_cover U hU]
  change ‖directional d none g (t,y)‖ ≤ _
  rw [eq_neg_of_add_eq_zero_left he,norm_neg]
  calc
    _ ≤ ∑ j, ‖A j (g (t,y)) (jointJet U [j] (t,cover3 y))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, K*L := Finset.sum_le_sum fun j _ =>
      ((A j _).le_opNorm _).trans (mul_le_mul (hA t ht _ j) (hSpace t ht _ j) (norm_nonneg _) hK)
    _ = 3*K*L := by simp [nsmul_eq_mul,mul_assoc]

theorem coefficient_and_differential_bounded {O : Type} [NormedAddCommGroup O] [NormedSpace ℝ O]
    (F : E → O) (hF : ContDiff ℝ 1 F) (J : Set E) (hJ : IsCompact J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ J, ‖F z‖ ≤ K ∧ ∀ a, ‖fderiv ℝ F z a‖ ≤ K * ‖a‖ := by
  obtain ⟨L,hL⟩ := hJ.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn (hF.continuous_fderiv le_rfl).continuousOn
  refine ⟨max (max L M) 0,le_max_right _ _,fun z hz => ⟨?_,?_⟩⟩
  · exact ((hL z hz).trans (le_max_left _ _)).trans (le_max_left _ _)
  · intro a
    exact ((fderiv ℝ F z).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (((hM z hz).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg _))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_state_time_bound
#print axioms Cusp.LocalConstruction.coefficient_and_differential_bounded
