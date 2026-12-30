import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.RecoveryProductChain
import MHDFourCusp.TiltedMixedWeight
import MHDFourCusp.RecoveryProductShift
import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open Commutator (splits)
open PressureRows (Chart Axis D dy)
open scoped ContDiff

/-- The clock hits in the mixed term are split on the word with its
time letter already removed. Restoring either a side or a time letter
does not consume the degree lost to the coefficient hit. -/
theorem mixed_clock_hit_power {α β γ : Word} (i : Index) (hα : none ∈ α)
    (hp : 1 ≤ power α) (h : (β,γ) ∈ splits 1 (α.erase none)) :
    power (i :: γ) ≤ power α - 9/10 := by
  have hlen := (Recovery.removed hα (rfl : α.length = α.length)).1
  have hn := List.count_pos_iff.mpr hα
  have ht : (α.erase none).count none + 1 = α.count none := by
    rw [List.count_erase_self]
    omega
  have he : degree (α.erase none) + 6/5 = degree α := by
    simp only [degree,Weights.degree,← hlen,← ht,Nat.cast_add,Nat.cast_one]
    ring
  have hb : (1:ℝ) ≤ β.length := by exact_mod_cast (Commutator.order_of_split h).1
  have hβ := degree_lo β
  have hs := split_degree h
  have hu : degree (i :: γ) ≤ degree γ + 6/5 := by
    rw [cons_degree]
    split <;> linarith
  rw [power_eq]
  exact max_le (by linarith) (by linarith only [hb,hβ,he,hs,hu,degree_weight α])

/-- A single coefficient-hit sum in the mixed identity, paid by weak source
jets at their original weights. The low clock derivatives are separate. -/
theorem mixed_clock_hit_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Word) (i : Index) (x : Point) (l : Point → ℝ) (R : Point → F)
    (N : ℕ) (m z Γ B : ℝ) (hm : 0 < m) (hm₁ : m ≤ 1)
    (hz : 0 ≤ z) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hl : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := F) l) x‖ ≤ Γ)
    (hR : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (z * ‖jet β R x‖) ≤ B) :
    m ^ (power α - 9/10) * (z * ‖lowerClock l (α.erase none) (step i R) x‖)
      ≤ (2:ℝ)^N * (Γ * B) := by
  let w := m ^ (power α - 9/10)
  let δ := α.erase none
  let T := fun b : Word × Word =>
    jet b.1 (clockScalar (F := F) l) x (jet b.2 (step i R) x)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hδ := (Recovery.removed hα (rfl : α.length = α.length)).1
  change δ.length + 1 = α.length at hδ
  have hterm (b : Word × Word) (hb : b ∈ splits 1 δ) :
      (w*z) * ‖T b‖ ≤ Γ*B := by
    obtain ⟨β,γ⟩ := b
    have hlen := Commutator.order_of_split hb
    change 1 ≤ β.length ∧ β.length + γ.length = δ.length at hlen
    have hdata : w * (z * ‖jet γ (step i R) x‖) ≤ B := by
      rw [← jet_cons i γ R]
      exact weaken hm hm₁ (mixed_clock_hit_power i hα hp hb)
        (mul_nonneg hz (norm_nonneg _)) (hR _ (by simp) (by simp only [List.length_cons]; omega))
    have hlin : ‖T (β,γ)‖ ≤ Γ * ‖jet γ (step i R) x‖ :=
      ((jet β (clockScalar (F := F) l) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hl β (by omega) (by omega)) (norm_nonneg _))
    calc
      _ ≤ (w*z) * (Γ * ‖jet γ (step i R) x‖) :=
        mul_le_mul_of_nonneg_left hlin (mul_nonneg hw hz)
      _ = Γ * (w * (z * ‖jet γ (step i R) x‖)) := by ring
      _ ≤ Γ*B := mul_le_mul_of_nonneg_left hdata hΓ
  have hsum := sum_le (splits 1 δ) T (mul_nonneg hw hz) hterm
  have hc : ((splits 1 δ).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 δ).trans (Nat.pow_le_pow_right (by decide) (show δ.length ≤ N by omega))
  rw [mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ hB))

/-- Pair the two actual clock-hit terms of the mixed remainder with a
weakly measured top-order test vector. Their joint spacing loss is
only one tenth, once the weak norm of the actual RHS jets is supplied. -/
theorem entrance_mixed_clock_hits_pair
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (i : Axis) (α : Word) (N : ℕ) (m Γg Γa B Z U : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmJ : m ≤ q.J (affineClock t d₀ g x))
    (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hg : 0 ≤ Γg) (ha : 0 ≤ Γa) (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hweight : m ^ power α * (Real.sqrt (q.J (affineClock t d₀ g x)) * Z) ≤ U)
    (hgjet : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γg)
    (hajet : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) (fun z => -(t z * D (dy i) g z))) x‖ ≤ Γa)
    (hR : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (affineClock t d₀ g x)) *
        ‖jet β (nativeRhs q ∘ affineClock t d₀ g) x‖) ≤ B) :
    let R := nativeRhs q ∘ affineClock t d₀ g
    let β := α.erase none
    let H := lowerClock g β (step (sideIndex i) R) x +
      lowerClock (fun z => -(t z * D (dy i) g z)) β (step none R) x
    m ^ (2*power α) * (Z * ‖H‖) ≤
      m ^ (-(1/10 : ℝ)) * (U * ((2:ℝ)^N * ((Γg+Γa)*B))) := by
  intro R β H
  let J := q.J (affineClock t d₀ g x)
  let a := fun z => -(t z * D (dy i) g z)
  let G := lowerClock g β (step (sideIndex i) R) x
  let L := lowerClock a β (step none R) x
  let w := m ^ (power α - 9/10)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hG := mixed_clock_hit_bound α (sideIndex i) x g R N m (Real.sqrt J) Γg B
    hm hm₁ (Real.sqrt_nonneg _) hg hB hα hp hN hgjet hR
  have hL := mixed_clock_hit_bound α none x a R N m (Real.sqrt J) Γa B
    hm hm₁ (Real.sqrt_nonneg _) ha hB hα hp hN hajet hR
  change w * (Real.sqrt J * ‖G‖) ≤ _ at hG
  change w * (Real.sqrt J * ‖L‖) ≤ _ at hL
  have hsum : w * (Real.sqrt J * ‖H‖) ≤ (2:ℝ)^N * ((Γg+Γa)*B) := calc
    _ ≤ w * (Real.sqrt J * (‖G‖ + ‖L‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_add_le G L) (Real.sqrt_nonneg _)) hw
    _ = w * (Real.sqrt J * ‖G‖) + w * (Real.sqrt J * ‖L‖) := by ring
    _ ≤ (2:ℝ)^N * (Γg*B) + (2:ℝ)^N * (Γa*B) := add_le_add hG hL
    _ = _ := by ring
  simpa only [show (9/10 : ℝ)-1 = -(1/10 : ℝ) by norm_num] using
    (weak_pair_shift hm hmJ hZ (norm_nonneg H) hU hweight hsum)

/-- The principal side replacement has one fewer time letter. Its
weak-weak pairing therefore loses seven tenths, not one full power. -/
theorem entrance_mixed_side_pair
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (i : Axis) (α : Word) (N : ℕ) (m B Z U : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmJ : m ≤ q.J (affineClock t d₀ g x))
    (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hweight : m ^ power α * (Real.sqrt (q.J (affineClock t d₀ g x)) * Z) ≤ U)
    (hR : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (affineClock t d₀ g x)) *
        ‖jet β (nativeRhs q ∘ affineClock t d₀ g) x‖) ≤ B) :
    let R := nativeRhs q ∘ affineClock t d₀ g
    let β := α.erase none
    let P := fixedVMap (q.V (affineClock t d₀ g x))
    m ^ (2*power α) *
      (Z * ‖g x • P (jet β (step (sideIndex i) R) x)‖) ≤
      m ^ (-(7/10 : ℝ)) * (U * ((|g x| * ‖P‖) * B)) := by
  intro R β P
  let J := q.J (affineClock t d₀ g x)
  let W := jet β (step (sideIndex i) R) x
  have hlen := (Recovery.removed hα (rfl : α.length = α.length)).1
  have hs : sideIndex i ≠ none := by simp [sideIndex]
  have hW : m ^ (power α - 3/10) * (Real.sqrt J * ‖W‖) ≤ B := by
    change m ^ (power α - 3/10) * (Real.sqrt J * ‖jet β (step (sideIndex i) R) x‖) ≤ B
    rw [← jet_cons (sideIndex i) β R]
    exact weaken hm hm₁ (time_le hα hs hp)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (hR _ (by simp) (by simpa only [List.length_cons, β, hlen] using hN))
  have hnorm : ‖g x • P W‖ ≤ (|g x| * ‖P‖) * ‖W‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm W) (abs_nonneg _)
  have hE : m ^ (power α - 3/10) * (Real.sqrt J * ‖g x • P W‖) ≤
      (|g x| * ‖P‖) * B := calc
    _ ≤ m ^ (power α - 3/10) * (Real.sqrt J * ((|g x| * ‖P‖) * ‖W‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ = (|g x| * ‖P‖) * (m ^ (power α - 3/10) * (Real.sqrt J * ‖W‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  simpa only [show (3/10 : ℝ)-1 = -(7/10 : ℝ) by norm_num] using
    (weak_pair_shift hm hmJ hZ (norm_nonneg (g x • P W)) hU hweight hE)

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.mixed_clock_hit_bound


#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_mixed_clock_hits_pair

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_mixed_side_pair
