import FriedrichsFullLowJet
import FriedrichsExactRemainderPointwise
import Mathlib.Algebra.Order.Chebyshev

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6
local notation "pw" => positiveWords (Fin 3)
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} {S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def exactForcing (U f : Cylinder3 p q → E) (A : Fin 3 → E → E →L[ℝ] E)
    (α : List (Fin 3)) (x : Cylinder3 p q) : E :=
  -∑ j, (cylinderTransportRemainder j α (A j) U x +
    A j (U x) (cylinderJet ax (j::α) f x))

def profileJetDensity (f : Cylinder3 p q → E) (x : Cylinder3 p q) : ℝ :=
  ∑ β ∈ (StripNorm.words (Fin 3) 7).filter (fun β => β ≠ []), ‖cylinderJet ax β f x‖ ^ 2

/-- The true differentiated forcing is controlled by the six-jet
energy of the perturbation, plus a fixed profile density. -/
theorem exact_forcing_square_bound
    (U : S → Cylinder3 p q → E) (f : Cylinder3 p q → E)
    (hU : ∀ s, ContDiff ℝ ∞ (U s ∘ cover3)) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hFb : ∃ F : ℝ, 0 ≤ F ∧ ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ F)
    (hF : ∀ β, β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (K : Set E) (hK : IsCompact K) (hRange : ∀ s x, U s x ∈ K)
    (T : ℝ) (hT : 0 ≤ T)
    (hEn : ∀ s, Integrable (trueSixDensity (fun x => U s x-f x)) ∧
        (∫ x, trueSixDensity (fun x => U s x-f x) x) ≤ T) :
    Integrable (profileJetDensity f) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s : S) (α : List (Fin 3)), α ∈ sw → ∀ (x : Cylinder3 p q),
      ‖exactForcing (U s) f A α x‖^2 ≤
        C * (trueSixDensity (E := E) (fun y : Cylinder3 p q => U s y - f y) x + profileJetDensity f x) := by
  let P := (StripNorm.words (Fin 3) 7).filter fun β => β ≠ []
  have hPm (β) : β ∈ P ↔ β ≠ [] ∧ β.length ≤ 7 := by
    simp [P,StripNorm.mem_words,and_comm]
  have hPint : Integrable (profileJetDensity f) := by
    unfold profileJetDensity
    apply integrable_finset_sum
    intro β hb
    have h := hF β (hPm β |>.mp hb).1 (hPm β |>.mp hb).2
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine ⟨hPint,?_⟩
  obtain ⟨F,hF₀,hF₁⟩ := hFb
  obtain ⟨L,hL₀,hlow⟩ := cylinder_full_low_jet_bound (p := p) (q := q) (E := E) T F hT hF₀
  let w := fun s x => U s x - f x
  have hw (s : S) : ContDiff ℝ ∞ (w s ∘ cover3) := (hU s).sub hf
  have hsplit s β x : cylinderJet ax β (U s) x =
      cylinderJet ax β (w s) x + cylinderJet ax β f x := by
    have he : (fun y => w s y + f y) = U s := funext (fun y => sub_add_cancel _ _)
    rw [← he]
    exact cylinderJet_add β (w s) f (hw s) hf x
  have hLp s β (hb : β ∈ pw) : MemLp (cylinderJet ax β (U s)) 2 volume := by
    have hb' := mem_positiveWords.mp hb
    rw [funext (hsplit s β)]
    exact (trueSix_memLp _ (hw s) (hEn s).1 _ hb'.2).add
      (hF β hb'.1 (by omega))
  have hR (a : {β // β ∈ sw}) (j : Fin 3) :=
    cylinder_transport_remainder_uniform_pointwise U hU (A j) (hA j) K hK hRange L
      (fun s β hb x => hlow (U s) f (hU s) hf hF₁ (hEn s).1 (hEn s).2 β hb x)
      hLp j a.val (StripNorm.mem_words.mp a.property)
  choose M hM hEst using hR
  let M₀ := ∑ a : {β // β ∈ sw}, ∑ j : Fin 3, M a j
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM _ _
  have hMM (a : {β // β ∈ sw}) (j : Fin 3) : M a j ≤ M₀ :=
    (Finset.single_le_sum (f := M a) (fun i _ => hM a i) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ j, M a j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hM _ _) (Finset.mem_univ a))
  have hB (j : Fin 3) : ∃ B : ℝ, ∀ y ∈ K, ‖A j y‖ ≤ B :=
    hK.exists_bound_of_continuousOn (hA j).continuous.continuousOn
  choose B hB using hB
  let B₀ := ∑ j, max (B j) 0
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => le_max_right (B j) 0
  have hBB j y (hy : y ∈ K) : ‖A j y‖ ≤ B₀ :=
    ((hB j y hy).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun i _ => le_max_right (B i) 0) (Finset.mem_univ j))
  let m : ℝ := (pw).card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨3 * (2*(2*M₀^2 * m) + 2*B₀^2) * 3, mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hm))
    (mul_nonneg (by norm_num) (sq_nonneg _)))) (by norm_num),?_⟩
  intro s α hα x
  let a : {β // β ∈ sw} := ⟨α,hα⟩
  let H := trueSixDensity (w s) x + profileJetDensity f x
  have hW : 0 ≤ trueSixDensity (w s) x := trueSixDensity_nonneg _ _
  have hP : 0 ≤ profileJetDensity f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ H := add_nonneg hW hP
  have hL2 (β : List (Fin 3)) (hb : β ∈ pw) :
      ‖cylinderJet ax β (U s) x‖^2 ≤
        2*(‖cylinderJet ax β (w s) x‖^2 + ‖cylinderJet ax β f x‖^2) := by
    rw [hsplit]
    have h := norm_add_le (cylinderJet ax β (w s) x) (cylinderJet ax β f x)
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖cylinderJet ax β (w s) x‖ - ‖cylinderJet ax β f x‖)]
  have hS : (∑ β ∈ pw, ‖cylinderJet ax β (U s) x‖)^2 ≤ m * (2*H) := by
    refine (sq_sum_le_card_mul_sum_sq (s := pw) (f := fun β => ‖cylinderJet ax β (U s) x‖)).trans (mul_le_mul_of_nonneg_left ?_ hm)
    calc
      _ ≤ ∑ β ∈ pw, 2*(‖cylinderJet ax β (w s) x‖^2 + ‖cylinderJet ax β f x‖^2) :=
        Finset.sum_le_sum hL2
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _))
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb => (hPm b).mpr ⟨(mem_positiveWords.mp hb).1,by have := (mem_positiveWords.mp hb).2; omega⟩)
            (fun _ _ _ => sq_nonneg _))
  let Z := fun j => cylinderTransportRemainder j α (A j) (U s) x
  let Y := fun j => A j (U s x) (cylinderJet ax (j::α) f x)
  have hZ j : ‖Z j‖^2 ≤ (2*M₀^2 * m)*H := by
    have hh := (hEst a j s).2 x
    have hs₀ : 0 ≤ ∑ β ∈ pw, ‖cylinderJet ax β (U s) x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h := pow_le_pow_left₀ (norm_nonneg (Z j))
      (hh.trans (mul_le_mul_of_nonneg_right (hMM a j) hs₀)) 2
    rw [mul_pow] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg _))).trans_eq (by ring)
  have hY j : ‖Y j‖^2 ≤ B₀^2 * H := by
    have h := ((A j (U s x)).le_opNorm (cylinderJet ax (j::α) f x)).trans
      (mul_le_mul_of_nonneg_right (hBB j _ (hRange s x)) (norm_nonneg _))
    have hh := pow_le_pow_left₀ (norm_nonneg (Y j)) h 2
    rw [mul_pow] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun β => ‖cylinderJet ax β f x‖^2)
      (fun _ _ => sq_nonneg _) ((hPm _).mpr ⟨by simp,by simpa using Nat.succ_le_succ (StripNorm.mem_words.mp hα)⟩)).trans
      (le_add_of_nonneg_left hW)
  change ‖-(∑ j, (Z j + Y j))‖^2 ≤ _
  rw [norm_neg]
  calc
    _ ≤ (∑ j, ‖Z j + Y j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((Finset.univ : Finset (Fin 3)).card : ℝ) * ∑ j, ‖Z j + Y j‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ ((Finset.univ : Finset (Fin 3)).card : ℝ) * ∑ _ : Fin 3, (2*(2*M₀^2 * m) + 2*B₀^2)*H := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have hh := pow_le_pow_left₀ (norm_nonneg (Z j + Y j)) (norm_add_le (Z j) (Y j)) 2
      nlinarith [hZ j,hY j,sq_nonneg (‖Z j‖ - ‖Y j‖)]
    _ = _ := by simp [nsmul_eq_mul]; ring
end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_forcing_square_bound
