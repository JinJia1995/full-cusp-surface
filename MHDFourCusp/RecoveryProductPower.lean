import MHDFourCusp.RecoveryEstimate
import MHDFourCusp.PressureDensity

/-!
# Weights in products of pressure columns

Keep one derivative in the weighted square norm. The shorter factor is
estimated in supremum, through half of the total order. Its exponent
is zero up to degree 12. For a higher degree it allows the loss of a
half-power of the spacing and two spatial derivatives in Sobolev.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

def degree (α : Word) : ℝ := Weights.degree α.length (α.count none)
def power (α : Word) : ℝ := StripNorm.lowPower 3 none α
def low (α : Word) : ℝ := max 0 (degree α - 12)

variable {α β γ : Word} {N : ℕ} {m T C D S a b : ℝ}

theorem power_eq (α : Word) : power α = max 0 (degree α - 96/5) := by
  rw [power, StripNorm.lowPower, Top.count_eq]
  change Weights.b (Weights.s₀ 3) α.length (α.count none) = _
  norm_num [Weights.b,Weights.s₀,Weights.sob,degree]

theorem power_nonneg (α : Word) : 0 ≤ power α := Weights.b_nonneg _ _ _

theorem degree_lo (α : Word) : 9/10 * (α.length:ℝ) ≤ degree α :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem degree_hi (α : Word) : degree α ≤ 6/5 * (α.length:ℝ) := by
  have h : (α.count none : ℝ) ≤ α.length := by exact_mod_cast (List.count_le_length (a := none) (l := α))
  unfold degree Weights.degree
  linarith

theorem degree_pos (α : Word) : 0 ≤ degree α :=
  (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans (degree_lo α)

theorem power_mono (h : degree β ≤ degree α) : power β ≤ power α := by
  rw [power_eq, power_eq]
  exact max_le_max le_rfl (by linarith)

theorem degree_weight (α : Word) : degree α ≤ power α + 96/5 := by
  rw [power_eq]
  linarith only [le_max_right (0:ℝ) (degree α - 96/5)]

theorem cons_degree (i : Index) (α : Word) :
    degree (i::α) = degree α + (if i = none then 6/5 else 9/10) := by
  simp only [degree,Weights.degree,List.length_cons,List.count_cons,beq_iff_eq]
  split <;> push_cast <;> ring

theorem split_time {k : ℕ} (h : (β,γ) ∈ Commutator.splits k α) :
    β.count none + γ.count none = α.count none := by
  have h' : StripNorm.timeCount none β + StripNorm.timeCount none γ =
      StripNorm.timeCount none α := by
    unfold StripNorm.timeCount
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (Commutator.count_of_split h none)
  simp only [Top.count_eq,Top.count] at h'
  exact_mod_cast h'

theorem split_degree {k : ℕ} (h : (β,γ) ∈ Commutator.splits k α) :
    degree β + degree γ = degree α := by
  simp only [degree,Weights.degree, ← (Commutator.order_of_split h).2,
    ← split_time h,Nat.cast_add]
  ring

theorem low_le (h : degree β + degree γ = degree α) : low β + low γ ≤ low α := by
  unfold low
  have hp := degree_pos β
  have hq := degree_pos γ
  by_cases h₁ : degree β ≤ 12
  · rw [max_eq_left (sub_nonpos.mpr h₁), zero_add]
    exact max_le_max le_rfl (by linarith)
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h₁))]
  by_cases h₂ : degree γ ≤ 12
  · rw [max_eq_left (sub_nonpos.mpr h₂), add_zero]
    exact le_max_of_le_right (by linarith)
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h₂))]
  exact le_max_of_le_right (by linarith)

theorem mixed_le (hl : β.length ≤ γ.length) (hb : power γ ≤ S)
    (h : degree β + degree γ ≤ S + 21) : low β + power γ ≤ S := by
  have hn : (β.length:ℝ) ≤ γ.length := by exact_mod_cast hl
  have he := degree_hi β
  have hg := degree_lo γ
  by_cases hp : degree β ≤ 12
  · rw [low, max_eq_left (sub_nonpos.mpr hp), zero_add]
    exact hb
  · rw [low, max_eq_right (sub_nonneg.mpr (le_of_not_ge hp)), power_eq]
    by_cases hq : degree γ ≤ 96/5
    · rw [max_eq_left (sub_nonpos.mpr hq)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hq))]
      linarith

/-- Pointwise estimates in the two weights. T measures the positive
derivatives of the state. It does not include a constant term. -/
structure Bound (N : ℕ) (m T C : ℝ) (α : Word) (a : ℝ) : Prop where
  sup : 2 * α.length ≤ N + 1 → m ^ low α * a ≤ C
  high : 0 < α.length → m ^ power α * a ≤ C * T

theorem weaken (hm : 0 < m) (hm' : m ≤ 1) {s : ℝ} (hs : s ≤ S)
    (ha : 0 ≤ a) (h : m ^ s * a ≤ b) : m ^ S * a ≤ b :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm' hs) ha).trans h

theorem multiply (hm : 0 < m) (hm' : m ≤ 1)
    {p q : ℝ} (hs : p + q ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : m ^ p * a ≤ C) (h₂ : m ^ q * b ≤ D) : m ^ S * (a*b) ≤ C*D := by
  apply weaken hm hm' hs (mul_nonneg ha hb)
  rw [Real.rpow_add hm, mul_mul_mul_comm]
  exact mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_pos_of_pos hm _).le hb)
    ((mul_nonneg (Real.rpow_pos_of_pos hm _).le ha).trans h₁)

theorem split_bound (hm : 0 < m) (hm' : m ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : Bound N m T C β a) (hγ : Bound N m T D γ b)
    (hn : 0 < β.length + γ.length) (hl : β.length + γ.length ≤ N + 1)
    (h₁ : power β ≤ S) (h₂ : power γ ≤ S)
    (hd : degree β + degree γ ≤ S + 21) : m ^ S * (a*b) ≤ C*D*T := by
  rcases le_total β.length γ.length with h | h
  · rw [mul_assoc C]
    exact multiply hm hm' (mixed_le h h₂ hd) ha hb (hβ.sup (by omega)) (hγ.high (by omega))
  · rw [mul_comm a b, mul_comm C D, mul_assoc D]
    rw [add_comm] at hd
    exact multiply hm hm' (mixed_le h h₁ hd) hb ha (hγ.sup (by omega)) (hβ.high (by omega))

theorem chain_bound (hm : 0 < m) (hm' : m ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : Bound N m T C β a) (hγ : Bound N m T D γ b)
    (hl : β.length + γ.length = α.length) (hn : α.length ≤ N)
    (hd : degree β + degree γ = degree α) : Bound N m T (C*D) α (a*b) where
  sup hu := multiply hm hm' (low_le hd) ha hb (hβ.sup (by omega)) (hγ.sup (by omega))
  high hu := split_bound hm hm' ha hb hβ hγ (by omega) (by omega)
    (power_mono (by linarith only [hd, degree_pos γ]))
    (power_mono (by linarith only [hd, degree_pos β]))
    (by linarith only [hd,degree_weight α])

theorem short_le (h : 1 ≤ power α) (hl : β.length < α.length)
    (ht : β.count none ≤ α.count none + 1) : power β ≤ power α - 3/5 := by
  have hn : (β.length:ℝ) + 1 ≤ α.length := by exact_mod_cast hl
  have hp : (β.count none:ℝ) ≤ (α.count none:ℝ) + 1 := by exact_mod_cast ht
  rw [power_eq β]
  refine max_le (by linarith) ?_
  have hh := degree_weight α
  unfold degree Weights.degree at hh ⊢
  linarith

theorem long_le (hl : β.length ≤ α.length) (ht : β.count none ≤ α.count none + 1) :
    power β ≤ power α + 3/10 := by
  have hn : (β.length:ℝ) ≤ α.length := by exact_mod_cast hl
  have hp : (β.count none:ℝ) ≤ (α.count none:ℝ) + 1 := by exact_mod_cast ht
  rw [power_eq β]
  refine max_le (by linarith only [power_nonneg α]) ?_
  have hh := degree_weight α
  unfold degree Weights.degree at hh ⊢
  linarith

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
