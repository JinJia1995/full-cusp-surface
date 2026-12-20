import PairCore
import LowTest

/-!
# The central pairing with MQ

The normal matrix is self-adjoint in the metric of the multiplier.
Moving it to the tested column removes the kernel component of Z.
Thus the term with no factor of J costs only the orthogonal length
on the central strip.
-/

namespace Cusp.StripNorm
open Frame Chain Column LocalEnergy
noncomputable section

def mqCost (L H : ℝ) : ℝ := 2 * L * (1 + L / 2) * L * Real.sqrt H

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L H : ℝ}

theorem mqCost_nonneg (hL : 1 ≤ L) (hH : 1 ≤ H) : 0 ≤ mqCost L H := by
  have hl := zero_le_one.trans hL
  have hh := zero_lt_one.trans_le hH
  exact mul_nonneg (by positivity) (Real.sqrt_pos_of_pos hh).le

/-- The unprojected estimate also applies away from the center.
The variable P is any square controlling the first input. -/
theorem mq_bound {M : E →L[ℝ] E} {S : Form E} {η χ P : ℝ} {z : E}
    (hη : |η| ≤ 1/2) (hχ : χ ^ 2 ≤ 1) (hL : 1 ≤ L) (hM : ‖M‖ ≤ L) (hS : ‖S‖ ≤ L)
    (hH : 1 ≤ H) (hz : ‖z‖ ^ 2 ≤ H * P) (w : E) :
    χ ^ 2 * (2 * S (z - η • M z) (M w)) ≤ Real.sqrt P * (mqCost L H * ‖w‖) := by
  have hl := zero_le_one.trans hL
  have hm (v : E) : ‖M v‖ ≤ L * ‖v‖ :=
    (M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))
  have hu : ‖z‖ ≤ Real.sqrt H * Real.sqrt P := by
    have h := Real.sqrt_le_sqrt hz
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (zero_le_one.trans hH)] at h
  have ht : ‖z - η • M z‖ ≤ (1 + L / 2) * (Real.sqrt H * Real.sqrt P) := by
    calc
      _ ≤ ‖z‖ + ‖η • M z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + (1/2) * (L * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (le_refl _) (mul_le_mul hη (hm z) (norm_nonneg _) (by norm_num))
      _ = (1 + L / 2) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hp : S (z - η • M z) (M w) ≤
      L * ((1 + L / 2) * (Real.sqrt H * Real.sqrt P)) * (L * ‖w‖) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (S.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul hS ht (norm_nonneg _) hl) (hm w) (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg χ)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) hχ).trans_eq ?_
  unfold mqCost
  ring

variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}

theorem mq_perp (f : Coercive.Family T E) (k : T) (η : ℝ) (z w : E) :
    f.A k (z - η • f.M k z) (f.M k w) =
      f.A k (f.perp k z - η • f.M k (f.perp k z)) (f.M k w) := by
  have hp : f.M k (z - η • f.M k z) =
      f.M k (f.perp k z - η • f.M k (f.perp k z)) := by
    simp only [map_sub, map_smul, f.map_perp]
  rw [← f.adjoint, hp, f.adjoint]

variable {κ ι D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {η : D → ℝ} {x : D}
  {ν : ℝ} {p : LowTest.Point f}

theorem LowLink.mq_center (g : LowLink e t a y b q r S η x ν p)
    (hη : |η x| ≤ 1/2) (hχ : p.χ ^ 2 ≤ 1) (hθ : p.θ = 1) (hL : 1 ≤ L)
    (hM : ‖(b.coeff (q x)).M‖ ≤ L) (hS : ‖S (q x)‖ ≤ L)
    (hh : 1 ≤ H) (hs : ∀ u, ‖u‖ ^ 2 ≤ H * S (q x) u u) (α : List κ) :
    p.χ ^ 2 * mqField e t a y b q r S η α x ≤
      Real.sqrt (p.x2 ((b.coeff (q x)).Z (column (mixed e α (q-r) x)))) *
        (mqCost L H * ‖qField e t a y b q r α x‖) := by
  obtain ⟨_, hA, hm, _⟩ := g.center
  let c := b.coeff (q x)
  let z := c.Z (column (mixed e α (q-r) x))
  let w := qField e t a y b q r α x
  have hp := mq_perp f p.j.k (η x) z w
  rw [hA, hm] at hp
  have hz : ‖f.perp p.j.k z‖ ^ 2 ≤ H * p.x2 z := by
    rw [LowTest.Point.x2, hθ, one_mul, Coercive.Family.sq, hA]
    exact hs _
  change p.χ ^ 2 * (2 * S (q x) (z - η x • (b.coeff (q x)).M z)
    ((b.coeff (q x)).M w)) ≤ _
  rw [hp]
  exact mq_bound hη hχ hL hM hS hh hz w

end
end Cusp.StripNorm
