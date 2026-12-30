import MHDFourCusp.RecoveryProductPower

/-!
# Smooth functions of the pressure variables

The chain rule with one distinguished derivative followed by the
ordered Leibniz rule gives the weighted bound by induction. The
induction also applies to operator-valued functions. In particular,
no separate estimates for derivatives of the matrices are assumed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open Commutator (splits)
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α β γ : Word} {N k : ℕ} {m T C D U S : ℝ} {x : Point}

theorem splits_length (k : ℕ) (α : Word) : (splits k α).length ≤ 2 ^ α.length := by
  induction α generalizing k with
  | nil => cases k <;> simp [splits]
  | cons i α ih =>
    simp only [splits,List.length_append,List.length_map,List.length_cons,pow_succ,mul_two]
    exact Nat.add_le_add (ih _) (ih _)

omit [NormedSpace ℝ E] in
theorem sum_le {ι : Type} (l : List ι) (f : ι → E) {w : ℝ} (hw : 0 ≤ w)
    (hf : ∀ a ∈ l, w * ‖f a‖ ≤ C) :
    w * ‖(l.map f).sum‖ ≤ (l.length:ℝ) * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm _ C]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
    rw [mul_add]
    exact add_le_add (hf _ (List.mem_cons_self ..)) (ih (fun j hj => hf _ (List.mem_cons_of_mem _ hj)))

omit [NormedSpace ℝ E] in
theorem sum_splits (hα : α.length ≤ N) (f : Word × Word → E)
    (hm : 0 < m) (hc : 0 ≤ C)
    (hf : ∀ β γ, (β,γ) ∈ splits k α → m ^ S * ‖f (β,γ)‖ ≤ C) :
    m ^ S * ‖((splits k α).map f).sum‖ ≤ (2:ℝ)^N * C := by
  refine (sum_le _ _ (Real.rpow_pos_of_pos hm S).le
    (fun a ha => hf a.1 a.2 ha)).trans (mul_le_mul_of_nonneg_right ?_ hc)
  exact_mod_cast (splits_length k α).trans (Nat.pow_le_pow_right (by decide) hα)

def Tame (N : ℕ) (m T C : ℝ) (Y : Point → E) (x : Point) : Prop :=
  ∀ α : Word, α.length ≤ N → Bound N m T C α ‖jet α Y x‖

variable {Y : Point → E} {K : Set E} {f : E → F}

theorem first_chain (hY : ContDiffAt ℝ ∞ Y x) (hf : ContDiffAt ℝ ∞ f (Y x))
    (i : Index) (α : Word) :
    jet (i :: α) (f ∘ Y) x = terms 0 α (fderiv ℝ f ∘ Y) (step i Y) x := by
  rw [chain hY hf (List.cons_ne_nil i α),jet_cons,separate]
  rfl

theorem chain_product {i : Index} (hα : (i :: α).length ≤ N)
    (hβ : Bound N m T C β ‖jet β (fderiv ℝ f ∘ Y) x‖)
    (hγ : Bound N m T U (i :: γ) ‖jet γ (step i Y) x‖)
    (hm : 0 < m) (hm' : m ≤ 1) (hh : (β,γ) ∈ splits k α) :
    Bound N m T (C*U) (i :: α) ‖jet β (fderiv ℝ f ∘ Y) x (jet γ (step i Y) x)‖ := by
  have he : β.length + (i :: γ).length = (i :: α).length := by
    rw [List.length_cons,List.length_cons, ← (Commutator.order_of_split hh).2]
    omega
  have hd : degree β + degree (i :: γ) = degree (i :: α) := by
    rw [cons_degree, cons_degree, ← split_degree hh]
    ring
  have hv := chain_bound hm hm' (norm_nonneg _) (norm_nonneg _) hβ hγ he hα hd
  exact ⟨fun h => (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
      (Real.rpow_pos_of_pos hm _).le).trans (hv.sup h),
    fun h => (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
      (Real.rpow_pos_of_pos hm _).le).trans (hv.high h)⟩

/-- Uniform in the spacing, the derivative bound T, the point and
the map Y, as long as the value of Y stays in the given compact set. -/
def Composition (N k : ℕ) (K : Set E) (U C : ℝ) (f : E → F) : Prop :=
  ∀ {m T : ℝ} {Y : Point → E} {x : Point},
    0 < m → m ≤ 1 → 0 ≤ T → ContDiffAt ℝ ∞ Y x → Y x ∈ K → Tame N m T U Y x →
    ∀ α : Word, α.length ≤ k → α.length ≤ N → Bound N m T C α ‖jet α (f ∘ Y) x‖

theorem compact_value (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖f z‖ ≤ C := by
  obtain ⟨C,hc⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  exact ⟨max 0 C,le_max_left _ _,fun z hz => (hc z hz).trans (le_max_right _ _)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem nil_bound (hf : ‖f (Y x)‖ ≤ C) :
    Bound N m T C [] ‖jet [] (f ∘ Y) x‖ := by
  constructor
  · intro _
    have he : low [] = 0 := by norm_num [low,degree,Weights.degree]
    rw [he,Real.rpow_zero,one_mul]
    exact hf
  · simp

theorem composition (N k : ℕ) (hK : IsCompact K) (hU : 0 ≤ U)
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) : ∃ C : ℝ, 0 ≤ C ∧ Composition N k K U C f := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,hC,hb⟩ := compact_value hK hf
    refine ⟨C,hC,?_⟩
    intro m T Y x hm hm' hT hY hy ht α hα _
    have he : α = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
    subst α
    exact nil_bound (hb _ hy)
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := compact_value hK hf
    obtain ⟨D,hD,hd⟩ := ih (f := fderiv ℝ f)
      (fun z hz => (hf z hz).fderiv_right (m := ∞) (by simp))
    refine ⟨max C (2^N * (D*U)),hC.trans (le_max_left _ _),?_⟩
    intro m T Y x hm hm' hT hY hy ht α hα hn
    cases α with
    | nil => exact nil_bound ((hb _ hy).trans (le_max_left _ _))
    | cons i α =>
      rw [first_chain hY (hf _ hy) i α]
      have hb' (β γ : Word) (hh : (β,γ) ∈ splits 0 α) :
          Bound N m T (D*U) (i :: α)
            ‖jet β (fderiv ℝ f ∘ Y) x (jet γ (step i Y) x)‖ := by
        have he := (Commutator.order_of_split hh).2
        simp only [List.length_cons] at hα hn
        apply chain_product _ _ _ hm hm' hh
        · simpa using hn
        · exact hd hm hm' hT hY hy ht β (by omega) (by omega)
        · simpa only [jet_cons] using ht (i :: γ) (by rw [List.length_cons];omega)
      have ha : α.length ≤ N := Nat.le_of_succ_le hn
      unfold terms
      constructor
      · intro h
        exact (sum_splits ha _ hm (mul_nonneg hD hU)
          (fun β γ hh => (hb' β γ hh).sup h)).trans (le_max_right _ _)
      · intro h
        refine (sum_splits ha _ hm (mul_nonneg (mul_nonneg hD hU) hT)
          (fun β γ hh => (hb' β γ hh).high h)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
