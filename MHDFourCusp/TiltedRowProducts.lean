import MHDFourCusp.TiltedInteriorActualEstimate
import MHDFourCusp.RecoveryHits

/-!
# Terms of the lower equation with two or more coefficient derivatives

The sum includes the endpoint where all the letters fall on the
coefficient. Two coefficient letters have degree at least 9/5. A
single derivative of the input has degree at most 6/5. Hence neither
factor needs a higher weight than the original word, even when the
weight exponent vanishes. Derivatives of the prescribed clock are
estimated separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open Cusp.Commutator (splits)
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem row_split_weights {α β γ η δ : Word} (i : Index)
    (hs : (β,γ) ∈ splits 2 α) (hd : (η,δ) ∈ splits 0 β) :
    power δ ≤ power α ∧ power (i::γ) ≤ power α ∧
      degree δ + degree (i::γ) ≤ power α + 21 := by
  have hb : (2:ℝ) ≤ β.length := by exact_mod_cast (Commutator.order_of_split hs).1
  have h₁ := split_degree hs
  have h₂ := split_degree hd
  have h₃ := degree_lo β
  have h₄ : degree (i::γ) ≤ degree γ + 6/5 := by
    rw [cons_degree]
    split <;> linarith
  exact ⟨power_mono (by linarith only [h₁,h₂,degree_pos η,degree_pos γ]),
    power_mono (by linarith only [h₁,h₃,h₄,hb]),
    by linarith only [h₁,h₂,h₄,degree_pos η,degree_weight α]⟩

theorem row_clock_product
    (l : Point → ℝ) (A : Point → Grad E →L[ℝ] F) (Y : Point → E)
    (x : Point) (α : Word) (N : ℕ) (m T U C Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N)
    (hl : ContDiffAt ℝ ∞ l x) (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C A x) (hYt : Tame N m T U Y x)
    (hLt : ∀ β : Word, β.length ≤ N → ‖jet β (clockScalar (F := Grad E →L[ℝ] F) l) x‖ ≤ Γ) :
    m ^ power α * ‖terms 2 α (fun y => l y • A y) (gradient Y) x‖ ≤
      (2:ℝ)^N * ((2:ℝ)^N * (Γ*(C*U*T))) := by
  let K := (2:ℝ)^N * (Γ*(C*U*T))
  have hK : 0 ≤ K := by unfold K; positivity
  rw [terms]
  refine sum_splits hα _ hm hK ?_
  intro β γ hs
  obtain ⟨hb,hlen⟩ := Commutator.order_of_split hs
  obtain ⟨i,hi⟩ := grad_max hY γ
  let V := jet γ (gradient Y) x
  let M := ContinuousLinearMap.apply ℝ F V
  let Q := clockScalar (F := Grad E →L[ℝ] F) l
  have hlQ : ContDiffAt ℝ ∞ Q x := hl.smul contDiffAt_const
  have hEq : jet β (fun y => l y • A y) x = terms 0 β Q A x := leibniz hlQ hA β
  change m ^ power α * ‖jet β (fun y => l y • A y) x V‖ ≤ K
  rw [hEq]
  change m ^ power α * ‖M (terms 0 β Q A x)‖ ≤ K
  rw [terms,map_list_sum,List.map_map]
  refine sum_splits (show β.length ≤ N by omega) _ hm
    (mul_nonneg hΓ (mul_nonneg (mul_nonneg hC hU) hT)) ?_
  intro η δ hd
  have hdlen := (Commutator.order_of_split hd).2
  change m ^ power α * ‖(jet η Q x (jet δ A x)) V‖ ≤ Γ*(C*U*T)
  obtain ⟨hdw,hgw,hdeg⟩ := row_split_weights i hs hd
  have hword : (i :: γ).length ≤ N := by simp only [List.length_cons]; omega
  have hprod : m ^ power α * (‖jet δ A x‖ * ‖jet (i :: γ) Y x‖) ≤ C*U*T :=
    split_bound hm hm₁ (norm_nonneg _) (norm_nonneg _) (hAt δ (by omega)) (hYt (i::γ) hword)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      hdw hgw hdeg
  calc
    _ ≤ m ^ power α * ((Γ * ‖jet δ A x‖) * ‖jet (i :: γ) Y x‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hm.le _)
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hi (norm_nonneg _) ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hLt η (by omega)) (norm_nonneg _))
      · positivity
    _ = Γ * (m ^ power α * (‖jet δ A x‖ * ‖jet (i :: γ) Y x‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hΓ

theorem row_terms_finite_sum {ι : Type} [DecidableEq ι]
    (s : Finset ι) (A : ι → Point → E →L[ℝ] F) (Y : Point → E)
    (x : Point) (α : Word) (hA : ∀ i ∈ s, ContDiffAt ℝ ∞ (A i) x) :
    terms 2 α (fun y => ∑ i ∈ s, A i y) Y x = ∑ i ∈ s, terms 2 α (A i) Y x := by
  induction s using Finset.induction_on with
  | empty => simp [terms,jet_zero,List.map_const,List.sum_replicate]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]
    simp only [Finset.sum_insert hi,terms,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro v _
    simp only [jet_add (hA i (Finset.mem_insert_self _ _))
      (ContDiffAt.sum fun j hj => hA j (Finset.mem_insert_of_mem hj)),ContinuousLinearMap.add_apply]

/-- On a spatial letter the time component is reserved for the
spacing estimate. On the time letter all components are retained. -/
def rowSlots (i : Index) (ξ : Grad E) : Grad E :=
  fun j => if i = none ∨ j ≠ none then ξ j else 0

def rowSingles (α : Word) (A : Point → Grad E →L[ℝ] F) (Y : Point → E) (x : Point) :=
  ∑ i, α.count i • step i A x (rowSlots i (jet (α.erase i) (gradient Y) x))

theorem row_slot_weight (α : Word) (i j : Index) (hi : i ∈ α)
    (hj : i = none ∨ j ≠ none) : power (j :: α.erase i) ≤ power α := by
  have hlen : (j :: α.erase i).length = α.length := (Recovery.removed hi rfl).1
  have hcnt : (j :: α.erase i).count none ≤ α.count none := by
    by_cases h : j = none
    · subst j
      have h₁ := hj.resolve_right (not_not.mpr rfl)
      subst i
      rw [List.count_cons_self,List.count_erase_self]
      have := List.count_pos_iff.mpr hi
      omega
    rw [List.count_cons_of_ne h]
    exact (Recovery.removed hi rfl).2
  have hc : ((j :: α.erase i).count none : ℝ) ≤ α.count none := by exact_mod_cast hcnt
  apply power_mono
  unfold degree Weights.degree
  rw [hlen]
  linarith only [hc]

theorem row_slots_bound (Y : Point → E) (x : Point) (α : Word) (i : Index)
    {N : ℕ} {m T U : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hα : α.length ≤ N) (hi : i ∈ α)
    (hY : ContDiffAt ℝ ∞ Y x) (hYt : Tame N m T U Y x) :
    m ^ power α * ‖rowSlots i (jet (α.erase i) (gradient Y) x)‖ ≤ U*T := by
  have hu := Real.rpow_pos_of_pos hm (power α)
  rw [mul_comm, ← le_div_iff₀ hu]
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ U*T / m ^ power α)).mpr ?_
  intro j
  unfold rowSlots
  split
  · rename_i hj
    rw [le_div_iff₀ hu,mul_comm,jet_gradient hY,← jet_cons]
    have hlen : (j :: α.erase i).length = α.length := (Recovery.removed hi rfl).1
    exact weaken hm hm₁ (row_slot_weight α i j hi hj) (norm_nonneg _)
      ((hYt _ (hlen.le.trans hα)).high (by simp))
  · rw [norm_zero]
    positivity

theorem row_singles_bound (A : Point → Grad E →L[ℝ] F) (Y : Point → E)
    (x : Point) (α : Word) {N : ℕ} {m T U K : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hα : α.length ≤ N)
    (hY : ContDiffAt ℝ ∞ Y x) (hYt : Tame N m T U Y x)
    (hA : ∀ i ∈ α, ‖step i A x‖ ≤ K) :
    m ^ power α * ‖rowSingles α A Y x‖ ≤ (α.length : ℝ) * (K * (U*T)) := by
  let u := m ^ power α
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  unfold rowSingles
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hu).trans ?_
  rw [Finset.mul_sum,← Recovery.count_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ α
  · let v := rowSlots i (jet (α.erase i) (gradient Y) x)
    have h : u * ‖v‖ ≤ U*T := row_slots_bound Y x α i hm hm₁ hT hU hα hi hY hYt
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm u]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (((step i A x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hA i hi) (norm_nonneg v))) hu).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h hK)
  · simp [List.count_eq_zero_of_not_mem hi]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.row_clock_product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.row_singles_bound
