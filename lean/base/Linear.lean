import FaadiBruno
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The coefficient of the highest state derivative in Section 8

Write q = (g,H), with g = (U,J,K) and H = (V,W). The input dz consists
of the first derivatives of z = (J,K,V,W) in the finite set of directions S.
We work with one row, whose output space F need not be its input space Z.
The estimates use compactness only in q and allow bounded dz in an
infinite-dimensional normed space.
-/

namespace Cusp.LinearPart

open Set
noncomputable section

variable {ι G H Z F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (S : Finset ι) (f : G × H → F) (A : ι → G × H → Z →L[ℝ] F)

/-- Differentiate the coefficients and source with dz held fixed. -/
def full (q : G × H) (dz : ι → Z) : G × H →L[ℝ] F :=
  fderiv ℝ f q - ∑ i ∈ S, (fderiv ℝ (A i) q).flip (dz i)

/-- The map Lᵣ in (weights-L) acts on H alone. -/
def L (q : G × H) (dz : ι → Z) : H →L[ℝ] F :=
  (full S f A q dz).comp (ContinuousLinearMap.inr ℝ G H)

theorem full_apply (q : G × H) (dz : ι → Z) (w : G × H) :
    full S f A q dz w =
      fderiv ℝ f q w - ∑ i ∈ S, fderiv ℝ (A i) q w (dz i) := by
  rw [full, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
  rfl

theorem L_apply (q : G × H) (dz : ι → Z) (h : H) :
    L S f A q dz h =
      fderiv ℝ f q (0,h) - ∑ i ∈ S, fderiv ℝ (A i) q (0,h) (dz i) :=
  full_apply S f A q dz (0,h)

theorem full_derivative {q : G × H} (dz : ι → Z)
    (hf : DifferentiableAt ℝ f q) (hA : ∀ i ∈ S, DifferentiableAt ℝ (A i) q) :
    HasFDerivAt (fun p => f p - ∑ i ∈ S, A i p (dz i)) (full S f A q dz) q := by
  apply hf.hasFDerivAt.sub
  apply HasFDerivAt.sum
  intro i hi
  simpa using (hA i hi).hasFDerivAt.clm_apply (hasFDerivAt_const (dz i) q)

theorem H_derivative {q : G × H} (dz : ι → Z)
    (hf : DifferentiableAt ℝ f q) (hA : ∀ i ∈ S, DifferentiableAt ℝ (A i) q) :
    HasFDerivAt (fun h : H => f (q + (0,h)) - ∑ i ∈ S, A i (q + (0,h)) (dz i))
      (L S f A q dz) 0 := by
  let inc := ContinuousLinearMap.inr ℝ G H
  have hi := (inc.hasFDerivAt (x := (0:H))).const_add q
  have hd := full_derivative S f A dz hf hA
  rw [show q = q + inc 0 by simp] at hd
  simpa only [map_zero, add_zero, Function.comp_def, inc, L] using
    hd.comp (f := fun h : H => q + inc h) 0 hi

/-- A continuous majorant which depends on a first derivative bound B
and the number of coordinate directions, independently of the order. -/
def majorant (B : ℝ) (q : G × H) :=
  ‖fderiv ℝ f q‖ + ∑ i ∈ S, ‖fderiv ℝ (A i) q‖ * B

theorem norm_full {q : G × H} {dz : ι → Z} {B : ℝ} (hz : ∀ i ∈ S, ‖dz i‖ ≤ B) :
    ‖full S f A q dz‖ ≤ majorant S f A B q := by
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro i hi
  apply ((fderiv ℝ (A i) q).flip.le_opNorm (dz i)).trans
  rw [ContinuousLinearMap.opNorm_flip]
  exact mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg (fderiv ℝ (A i) q))

theorem norm_L (q : G × H) (dz : ι → Z) : ‖L S f A q dz‖ ≤ ‖full S f A q dz‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  have he : ‖((0:G),h)‖ = ‖h‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact ((full S f A q dz).le_opNorm (0,h)).trans_eq (by rw [he])

variable {K : Set (G × H)}

set_option maxHeartbeats 800000 in
/-- Only local C¹ regularity at points of K is used. -/
theorem uniform (hK : IsCompact K) (B : ℝ)
    (hf : ∀ q ∈ K, ContDiffAt ℝ 1 f q)
    (hA : ∀ i ∈ S, ∀ q ∈ K, ContDiffAt ℝ 1 (A i) q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ dz : ι → Z, (∀ i ∈ S, ‖dz i‖ ≤ B) →
      ‖full S f A q dz‖ ≤ C ∧ ‖L S f A q dz‖ ≤ C := by
  have hfc : ContinuousOn (fderiv ℝ f) K := fun q hq =>
    ((hf q hq).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hac (i : ι) (hi : i ∈ S) : ContinuousOn (fderiv ℝ (A i)) K := fun q hq =>
    ((hA i hi q hq).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (majorant S f A B) K := by
    unfold majorant
    apply (ContinuousOn.norm (E := G × H →L[ℝ] F) (f := fderiv ℝ f) hfc).add
    refine continuousOn_finset_sum S ?_
    intro i hi
    have hn := ContinuousOn.norm (E := G × H →L[ℝ] Z →L[ℝ] F)
      (f := fderiv ℝ (A i)) (hac i hi)
    exact hn.mul (continuousOn_const (c := B))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro q hq dz hz
  have hm := hC q hq
  rw [Real.norm_eq_abs] at hm
  have hb := (norm_full S f A (q := q) hz).trans
    ((le_abs_self _).trans (hm.trans (le_max_left C 0)))
  exact ⟨hb, (norm_L S f A q dz).trans hb⟩

/-- Apply the uniform estimate when z is a fixed projection of q.
The bound is chosen before any high derivative h is supplied. -/
theorem uniform_projected (hK : IsCompact K) (P : G × H →L[ℝ] Z) (D : ℝ)
    (hf : ∀ q ∈ K, ContDiffAt ℝ 1 f q)
    (hA : ∀ i ∈ S, ∀ q ∈ K, ContDiffAt ℝ 1 (A i) q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ dq : ι → G × H, (∀ i ∈ S, ‖dq i‖ ≤ D) →
      ∀ h : H, ‖L S f A q (fun i => P (dq i)) h‖ ≤ C * ‖h‖ := by
  obtain ⟨C, hC, hb⟩ := uniform S f A hK (‖P‖ * D) hf hA
  refine ⟨C, hC, ?_⟩
  intro q hq dq hdq h
  have hz (i : ι) (hi : i ∈ S) : ‖P (dq i)‖ ≤ ‖P‖ * D :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdq i hi) (norm_nonneg P))
  exact ((L S f A q (fun i => P (dq i))).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (hb q hq _ hz).2 (norm_nonneg h))

/-- The three terms from the commuted equation with all derivatives on
the source or a coefficient. A subscript b refers to the reference. -/
def collected (fn fb : F) (an ab : ι → Z →L[ℝ] F) (dz db : ι → Z) :=
  fn - fb - (∑ i ∈ S, (an i - ab i) (db i)) - ∑ i ∈ S, an i (dz i - db i)

theorem collected_eq (fn fb : F) (an ab : ι → Z →L[ℝ] F) (dz db : ι → Z) :
    collected S fn fb an ab dz db =
      (fn - ∑ i ∈ S, an i (dz i)) - (fb - ∑ i ∈ S, ab i (db i)) := by
  simp only [collected, ContinuousLinearMap.sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

/-- The top argument w belongs to the reference. Each summand carries
a difference of first differentials or a difference of first derivatives. -/
def reference (q b : G × H) (dz db : ι → Z) (w : G × H) : F :=
  (fderiv ℝ f q - fderiv ℝ f b) w -
    (∑ i ∈ S, (fderiv ℝ (A i) q - fderiv ℝ (A i) b) w (db i)) -
      ∑ i ∈ S, fderiv ℝ (A i) q w (dz i - db i)

theorem reference_eq (q b : G × H) (dz db : ι → Z) (w : G × H) :
    reference S f A q b dz db w = (full S f A q dz - full S f A b db) w := by
  simp only [reference, ContinuousLinearMap.sub_apply, map_sub, full_apply,
    Finset.sum_sub_distrib]
  abel

/-- Insert the single-block term and the remaining chain-rule terms
for one coefficient row, before taking a difference. -/
theorem row_split (q w : G × H) (dz : ι → Z) (rf : F) (ra : ι → Z →L[ℝ] F) :
    fderiv ℝ f q w + rf - (∑ i ∈ S, (fderiv ℝ (A i) q w + ra i) (dz i)) =
      full S f A q dz w + (rf - ∑ i ∈ S, ra i (dz i)) := by
  simp only [full_apply, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  abel

/-- Exact splitting for an arbitrary multi-index. Here w is the top
reference derivative and (g,h) the top perturbation derivative. The
remainders rf, ra and their reference versions are kept with their signs.
The coefficient of h is exactly L evaluated on the full first jet dz. -/
theorem all_on_one (q b w : G × H) (g : G) (h : H) (dz db : ι → Z)
    (rf rb : F) (ra rab : ι → Z →L[ℝ] F) :
    collected S (fderiv ℝ f q (w + (g,h)) + rf) (fderiv ℝ f b w + rb)
      (fun i => fderiv ℝ (A i) q (w + (g,h)) + ra i)
      (fun i => fderiv ℝ (A i) b w + rab i) dz db =
    L S f A q dz h + full S f A q dz (g,0) + reference S f A q b dz db w +
      collected S rf rb ra rab dz db := by
  rw [collected_eq, row_split, row_split, collected_eq, reference_eq,
    ContinuousLinearMap.sub_apply, show (g,h) = ((g,(0:H)) + ((0:G),h)) by simp,
    map_add, map_add]
  change _ = full S f A q dz (0,h) + _ + _ + _
  abel

/-- Uniform bounds on the first differential and its variation on
a compact convex neighborhood. -/
structure Control {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : G × H → Y) (K : Set (G × H)) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ q ∈ K, ‖fderiv ℝ b q‖ ≤ C
  diff : ∀ q ∈ K, ∀ p ∈ K, ‖fderiv ℝ b q - fderiv ℝ b p‖ ≤ C * ‖q-p‖

set_option maxHeartbeats 800000 in
theorem control_exists {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : G × H → Y} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hb : ∀ q ∈ K, ContDiffAt ℝ 2 b q) : ∃ C : ℝ, Control b K C := by
  have h₁ (q : G × H) (hq : q ∈ K) : ContDiffAt ℝ 1 (fderiv ℝ b) q :=
    (hb q hq).fderiv_right (by norm_num)
  have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ b)) K :=
    fun q hq => ((h₁ q hq).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn (E := G × H →L[ℝ] Y) (f := fderiv ℝ b)
    (show ContinuousOn (fderiv ℝ b) K from
      fun q hq => (h₁ q hq).continuousAt.continuousWithinAt)
  obtain ⟨D, hd⟩ := hK.exists_bound_of_continuousOn
    (E := G × H →L[ℝ] G × H →L[ℝ] Y) (f := fderiv ℝ (fderiv ℝ b)) h₂
  refine ⟨max 0 (max C D), le_max_left _ _, ?_, ?_⟩
  · exact fun q hq => (hc q hq).trans ((le_max_left C D).trans (le_max_right _ _))
  · intro q hq p hp
    exact hcv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ b)
      (fun x hx => (h₁ x hx).differentiableAt le_rfl)
      (fun x hx => (hd x hx).trans ((le_max_right C D).trans (le_max_right _ _))) hp hq

set_option maxHeartbeats 800000 in
/-- The high derivative of the reference can be arbitrarily large.
All perturbation factors in its coefficient have order zero or one. -/
theorem reference_bound (hK : IsCompact K) (hcv : Convex ℝ K)
    (hf : ∀ q ∈ K, ContDiffAt ℝ 2 f q)
    (hA : ∀ i ∈ S, ∀ q ∈ K, ContDiffAt ℝ 2 (A i) q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ b ∈ K, ∀ (dz db : ι → Z) (B Δ : ℝ),
      0 ≤ B → 0 ≤ Δ → (∀ i ∈ S, ‖db i‖ ≤ B) → (∀ i ∈ S, ‖dz i - db i‖ ≤ Δ) →
      ∀ w, ‖reference S f A q b dz db w‖ ≤ C * ((1+B) * ‖q-b‖ + Δ) * ‖w‖ := by
  classical
  obtain ⟨C, hc⟩ := control_exists hK hcv hf
  have hcoeff (i : ι) : ∃ D : ℝ, i ∈ S → Control (A i) K D := by
    by_cases hi : i ∈ S
    · obtain ⟨d, hd⟩ := control_exists hK hcv (hA i hi)
      exact ⟨d, fun _ => hd⟩
    exact ⟨0, fun h => (hi h).elim⟩
  let D (i : ι) := (hcoeff i).choose
  have hd (i : ι) (hi : i ∈ S) : Control (A i) K (D i) := (hcoeff i).choose_spec hi
  have hd₀ : 0 ≤ ∑ i ∈ S, D i := Finset.sum_nonneg fun i hi => (hd i hi).nonneg
  refine ⟨C + ∑ i ∈ S, D i, add_nonneg hc.nonneg hd₀, ?_⟩
  intro q hq b hb dz db B Δ hB hΔ hdb hdz w
  have h₁ : ‖(fderiv ℝ f q - fderiv ℝ f b) w‖ ≤ C * ‖q-b‖ * ‖w‖ :=
    ((fderiv ℝ f q - fderiv ℝ f b).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hc.diff q hq b hb) (norm_nonneg w))
  have h₂ : ‖∑ i ∈ S, (fderiv ℝ (A i) q - fderiv ℝ (A i) b) w (db i)‖ ≤
      (∑ i ∈ S, D i) * ‖q-b‖ * ‖w‖ * B := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    let T := fderiv ℝ (A i) q - fderiv ℝ (A i) b
    have h := (T.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hd i hi).diff q hq b hb) (norm_nonneg w))
    exact ((T w).le_opNorm _).trans
      (mul_le_mul h (hdb i hi) (norm_nonneg (db i)) ((norm_nonneg (T w)).trans h))
  have h₃ : ‖∑ i ∈ S, fderiv ℝ (A i) q w (dz i - db i)‖ ≤
      (∑ i ∈ S, D i) * ‖w‖ * Δ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    let T := fderiv ℝ (A i) q
    have h := (T.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((hd i hi).size q hq) (norm_nonneg w))
    exact ((T w).le_opNorm _).trans
      (mul_le_mul h (hdz i hi) (norm_nonneg (dz i - db i)) ((norm_nonneg (T w)).trans h))
  unfold reference
  apply ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans
  have hC := hc.nonneg
  linarith only [mul_nonneg hd₀ (mul_nonneg (norm_nonneg (q-b)) (norm_nonneg w)),
    mul_nonneg hC (mul_nonneg (add_nonneg (mul_nonneg hB (norm_nonneg (q-b))) hΔ)
      (norm_nonneg w))]

open scoped ContDiff in
set_option maxHeartbeats 600000 in
/-- Substitute the mixed Fréchet derivatives in the coefficient identity.
Z is obtained from the state through a fixed projection P. The first
derivative multiplying L is evaluated on the actual graph q. -/
theorem mixed_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → E) (α : List ι) (ha : 0 < α.length) (x : E)
    (P : G × H →L[ℝ] Z) {q b : E → G × H}
    (hq : ContDiff ℝ ∞ q) (hb : ContDiff ℝ ∞ b)
    (hf : ContDiff ℝ ∞ f) (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    let dz := fun i => Chain.directional e i (P ∘ q) x
    let db := fun i => Chain.directional e i (P ∘ b) x
    let d := Chain.mixed e α (q - b) x
    collected S (Chain.mixed e α (f ∘ q) x) (Chain.mixed e α (f ∘ b) x)
      (fun i => Chain.mixed e α (A i ∘ q) x) (fun i => Chain.mixed e α (A i ∘ b) x) dz db =
      L S f A (q x) dz d.2 + full S f A (q x) dz (d.1,0) +
      reference S f A (q x) (b x) dz db (Chain.mixed e α b x) +
      collected S (Chain.remainder e α ha f q x) (Chain.remainder e α ha f b x)
        (fun i => Chain.remainder e α ha (A i) q x)
        (fun i => Chain.remainder e α ha (A i) b x) dz db := by
  intro dz db d
  have hd : Chain.mixed e α b x + (d.1,d.2) = Chain.mixed e α q x := by
    change Chain.mixed e α b x + Chain.mixed e α (q-b) x = _
    rw [Chain.mixed_sub e α hq hb, Pi.sub_apply]
    abel
  have h := all_on_one S f A (q x) (b x) (Chain.mixed e α b x) d.1 d.2 dz db
    (Chain.remainder e α ha f q x) (Chain.remainder e α ha f b x)
    (fun i => Chain.remainder e α ha (A i) q x)
    (fun i => Chain.remainder e α ha (A i) b x)
  rw [hd] at h
  rw [Chain.leading e α ha hq hf x, Chain.leading e α ha hb hf x,
    funext (fun i => Chain.leading e α ha hq (hA i) x),
    funext (fun i => Chain.leading e α ha hb (hA i) x)]
  exact h

end
end Cusp.LinearPart
