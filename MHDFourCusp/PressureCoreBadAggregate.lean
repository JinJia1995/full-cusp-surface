import MHDFourCusp.PressureCoreBadCost
import MHDFourCusp.NormalAggregation
import MHDFourCusp.NormalFactors

/-! Keep the outer and inner Leibniz sums as lists.  The coefficient
partition is indexed by an actual ordered partition of derivative slots. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Chain Commutator
open PressureRows (Chart Eigen)
open scoped BigOperators ContDiff

def badScalarSummand (e : Eigen) (q : Chart) (x : Point) (δ η : Word)
    (c : OrderedFinpartition δ.length) : ℝ :=
  (iteratedFDeriv ℝ c.length (speedByResidual e) (state q x)
    (fun i => jet (block δ c i) (state q) x))
       (hSlot (jet η (state q) x))

/-- The state component after a single coefficient partition. -/
def badStateSummand (e : Eigen) (q : Chart) (x : Point) (γ δ η : Word)
    (c : OrderedFinpartition δ.length) : State :=
  badScalarSummand e q x δ η c • vSlot (jet (normalIndex :: γ) (state q) x)

theorem badStateSummand_norm {q : Chart} {x : Point} {e : Eigen} {K : Set Q}
    {N : ℕ} {D : ℝ} (hd : Products.Derivatives K N D (speedByResidual e))
    (hz : state q x ∈ K) (γ δ η : Word) (c : OrderedFinpartition δ.length)
    (hn : δ.length ≤ N) :
    ‖badStateSummand e q x γ δ η c‖ ≤ D *
      ∏ i : Fin 2 ⊕ Fin c.length,
        Sum.elim (fun j => if j = 0 then ‖hSlot (jet η (state q) x)‖
          else ‖vSlot (jet (normalIndex :: γ) (state q) x)‖)
          (fun j => ‖jet (block δ c j) (state q) x‖) i := by
  rw [DotMHD.NormalAggregation.prod_slots]
  unfold badStateSummand badScalarSummand
  refine (speedByResidual_term_norm hd hz (c.length_le.trans hn) _ _ _).trans_eq ?_
  ring

def badExpanded (e : Eigen) (q : Chart) (x : Point) (α : Word) : State :=
  ((splits 1 α).map fun s =>
    ((splits 0 s.1).map fun u =>
      ∑ c : OrderedFinpartition u.1.length, badStateSummand e q x s.2 u.1 u.2 c).sum).sum

theorem bad_expand_one {q : Chart} {x : Point} {e : Eigen}
    (h : Smooth q x) (hr : (symbols e).RegularAt (state q x)) (β γ : Word) :
    (jet β (badOp e ∘ state q) x (jet γ (gradient (state q)) x)).1 =
      ((splits 0 β).map fun u =>
        ∑ c : OrderedFinpartition u.1.length,
          badStateSummand e q x γ u.1 u.2 c).sum := by
  let v := vSlot (jet (normalIndex :: γ) (state q) x)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs := speedByResidual_smooth hr
  rw [bad_term h hr, badScalar_jet h hs]
  change L (terms 0 β (speedByResidual e ∘ state q) (hSlot ∘ state q) x) = _
  rw [terms, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u hu
  let T := L.comp (ContinuousLinearMap.apply ℝ ℝ (hSlot (jet u.2 (state q) x)))
  change L (jet u.1 (speedByResidual e ∘ state q) x
    (jet u.2 (fun y => hSlot (state q y)) x)) = _
  rw [jet_linear h.packed hSlot, Products.partition u.1 h.packed hs]
  change T (∑ c : OrderedFinpartition u.1.length, _) = _
  rw [map_sum]
  simp only [T,L,v,badStateSummand,badScalarSummand,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]

theorem bad_terms_v {q : Chart} {x : Point} {e : Eigen}
    (h : Smooth q x) (hr : (symbols e).RegularAt (state q x)) (α : Word) :
    (terms 1 α (badOp e ∘ state q) (gradient (state q)) x).1 =
      badExpanded e q x α := by
  change (ContinuousLinearMap.fst ℝ State PressureRows.Bundle)
    (terms 1 α (badOp e ∘ state q) (gradient (state q)) x) = _
  rw [terms, map_list_sum, List.map_map, badExpanded]
  congr 1
  apply List.map_congr_left
  intro s _
  exact bad_expand_one h hr s.1 s.2

theorem badFactor_words (α β γ δ η : Word)
    (hOuter : (β,γ) ∈ splits 1 α) (hInner : (δ,η) ∈ splits 0 β)
    (c : OrderedFinpartition δ.length) :
    (∑ i, (DotMHD.NormalAggregation.factors δ η (normalIndex :: γ) c i).length) =
      α.length + 1 ∧
    (∑ i, (DotMHD.NormalAggregation.factors δ η (normalIndex :: γ) c i).count none) =
      α.count none := by
  have hn : normalIndex ≠ (none : Index) := by decide
  have hc : ∀ l : Word, @List.count Index instBEqOfDecidableEq none l = l.count none := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.count_cons,beq_iff_eq] at ih ⊢
      rw [ih]
  simpa only [hc] using DotMHD.NormalAggregation.slots_word_budget hn hOuter hInner c

/-- If each physical partition summand is paid by the same majorant,
the two Leibniz lists and the partition sum cost only fixed constants. -/
theorem badExpanded_pay {q : Chart} {x : Point} {e : Eigen} {α : Word}
    {N : ℕ} (hN : α.length ≤ N) {w A : ℝ} (hw : 0 ≤ w) (hA : 0 ≤ A)
    (hp : ∀ s ∈ splits 1 α, ∀ u ∈ splits 0 s.1,
      ∀ c : OrderedFinpartition u.1.length, w * ‖badStateSummand e q x s.2 u.1 u.2 c‖ ≤ A) :
    w * ‖badExpanded e q x α‖ ≤ (2 : ℝ)^N *
      (2^N * ((∑ l ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition l) : ℝ)) * A)) := by
  let P := ∑ l ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition l) : ℝ)
  let F := fun s u : Word × Word =>
    ∑ c : OrderedFinpartition u.1.length, badStateSummand e q x s.2 u.1 u.2 c
  unfold badExpanded
  change w * ‖((splits 1 α).map fun s => ((splits 0 s.1).map (F s)).sum).sum‖ ≤ _
  apply DotMHD.NormalAggregation.term_budget_state α N hN F hw (by positivity)
  intro s hs u hu
  have hle₁ : s.1.length ≤ α.length := Nat.le.intro (order_of_split hs).2
  have hle₂ : u.1.length ≤ s.1.length := Nat.le.intro (order_of_split hu).2
  have hle := (hle₂.trans hle₁).trans hN
  have hcount : (Fintype.card (OrderedFinpartition u.1.length) : ℝ) ≤ P :=
    Finset.single_le_sum (f := fun l => (Fintype.card (OrderedFinpartition l) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  calc
    _ ≤ w * ∑ c : OrderedFinpartition u.1.length, ‖badStateSummand e q x s.2 u.1 u.2 c‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ (Fintype.card (OrderedFinpartition u.1.length) : ℝ) * A := by
      rw [Finset.mul_sum]
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun c _ => hp s hs u hu c))
    _ ≤ P * A := mul_le_mul_of_nonneg_right hcount hA

end MHDFourCusp.MHD.PressureWord.CoreProjection
