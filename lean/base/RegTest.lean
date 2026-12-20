import EntryTransfer

/-!
# The regular energy identity for one column

Symmetry combines the two differentiated copies of the column.
After adding the fluxes, all its derivatives enter through the
equation. Each remaining coefficient derivative costs one square.
-/
namespace Cusp.Reg
open Chain LocalEnergy

variable {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : D → Form E} {q : D → E} {x : D}

theorem column_derivative (e : κ → D) (i : κ)
    (hb : DifferentiableAt ℝ B x) (hq : DifferentiableAt ℝ q x)
    (sym : ∀ v w, B x v w = B x w v) :
    directional e i (fun z => B z (q z) (q z)) x =
      2 * B x (q x) (directional e i q x) + directional e i B x (q x) (q x) := by
  have h₁ := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := D) (G := E) (H := E →L[ℝ] ℝ)
    hb.hasFDerivAt hq.hasFDerivAt
  have h := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := D) (G := E) (H := ℝ) h₁ hq.hasFDerivAt
  refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
  change B x (q x) (directional e i q x) + (B x (directional e i q x) (q x) +
    directional e i B x (q x) (q x)) = _
  rw [sym (directional e i q x) (q x),two_mul,add_assoc]

variable {J : Type*} [Fintype J] {e : κ → D} {t : κ} {σ : J → κ}
  {F : J → D → Form E} {C : J → E →L[ℝ] E} {M K r : ℝ}

theorem column_test (hm : 0 ≤ M) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hb : DifferentiableAt ℝ B x) (hf : ∀ j, DifferentiableAt ℝ (F j) x)
    (hq : DifferentiableAt ℝ q x)
    (sym : ∀ v w, B x v w = B x w v) (symF : ∀ j v w, F j x v w = F j x w v)
    (fact : ∀ j v w, F j x v w = B x v (C j w))
    (size : ‖B x‖ ≤ M) (db : ‖directional e t B x‖ ≤ M)
    (df : ∀ j, ‖directional e (σ j) (F j) x‖ ≤ M)
    (small : ‖q x‖ ≤ r)
    (src : ‖directional e t q x + ∑ j, C j (directional e (σ j) q x)‖ ≤ K*r) :
    directional e t (fun z => B z (q z) (q z)) x +
      ∑ j, directional e (σ j) (fun z => F j z (q z) (q z)) x ≤
        (2*M*K + M + (Fintype.card J : ℝ)*M)*r^2 := by
  let H := directional e t q x + ∑ j, C j (directional e (σ j) q x)
  have bound (A : Form E) (hA : ‖A‖ ≤ M) (v : E) {R : ℝ} (hR : 0 ≤ R)
      (hv : ‖v‖ ≤ R) : A (q x) v ≤ M * r * R := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    calc
      ‖A (q x) v‖ ≤ ‖A‖ * ‖q x‖ * ‖v‖ := A.le_opNorm₂ (q x) v
      _ ≤ ‖A‖ * ‖q x‖ * R := mul_le_mul_of_nonneg_left hv
        (mul_nonneg (norm_nonneg A) (norm_nonneg (q x)))
      _ ≤ M * r * R := mul_le_mul_of_nonneg_right
        (mul_le_mul hA small (norm_nonneg (q x)) hm) hR
  have single (A : Form E) (hA : ‖A‖ ≤ M) : A (q x) (q x) ≤ M*r^2 := by
    rw [sq,← mul_assoc]
    exact bound A hA _ hr small
  have force : 2 * B x (q x) H ≤ 2*M*K*r^2 := by
    refine (mul_le_mul_of_nonneg_left (bound _ size H (mul_nonneg hk hr) src)
      zero_le_two).trans_eq ?_
    ring
  have flux (j : J) :
      directional e (σ j) (fun z => F j z (q z) (q z)) x =
        2 * B x (q x) (C j (directional e (σ j) q x)) +
          directional e (σ j) (F j) x (q x) (q x) := by
    rw [column_derivative e (σ j) (hf j) hq (symF j),fact]
  have total : (∑ j, directional e (σ j) (F j) x (q x) (q x)) ≤
      (Fintype.card J : ℝ)*M*r^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => single _ (df j))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_assoc]
  rw [column_derivative e t hb hq sym, Finset.sum_congr rfl (fun j _ => flux j),
    Finset.sum_add_distrib,← Finset.mul_sum,← map_sum]
  calc
    _ = 2 * B x (q x) H + directional e t B x (q x) (q x) +
          ∑ j, directional e (σ j) (F j) x (q x) (q x) := by
      unfold H
      rw [map_add,mul_add]
      abel
    _ ≤ 2*M*K*r^2 + M*r^2 + (Fintype.card J : ℝ)*M*r^2 :=
      add_le_add (add_le_add force (single _ db)) total
    _ = _ := by rw [add_mul,add_mul]

end Cusp.Reg
