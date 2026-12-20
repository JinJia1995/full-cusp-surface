import Hit
import Singleton

/-!
# Time differentiation of a time coefficient

For each pair consisting of an equation direction and a derivative on
the coefficient, only the time-time pair is kept explicitly. If the
coefficient is constant this contribution vanishes. If the coefficient
is J and the state is V, it is p times J_t times the original V column.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ} {α : List ι}
  {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

/-- Either the coefficient provides the spacing factor for a spatial hit,
or the state has an unweighted bound. Geometry uses the shifted weight.
Normal recovery uses the original weight with a loss of three tenths. -/
def First (m : Measure Ω) (P : Family T Ω) (d : ℕ) (e : ι → E) (t : ι)
    (X : T → Ω → E) (q r : T → E → F) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ∀ j i, i ∈ α → (i = t → ν j ≠ t) →
    (∀ s z, ‖Commutator.directional e i (A j ∘ q s) (X s z)‖ ≤
      B * (if i = t then 1 else Real.sqrt (P.J s z))) ∨
    ((∀ s z, ‖Commutator.directional e i (A j ∘ q s) (X s z)‖ ≤ B) ∧
      (Control m (Selection.flat P)
        (Slice.weight P d (Exchange.shift i (ν j) α).length ((Exchange.shift i (ν j) α).count t))
        (fun s z => mixed e (Exchange.shift i (ν j) α)
          ((Z j ∘ q s) - (Z j ∘ r s)) (X s z)) ∨
       Control m (Selection.flat P)
        (Selection.adjusted P d α.length (α.count t) (-3/10))
        (fun s z => mixed e (Exchange.shift i (ν j) α)
          ((Z j ∘ q s) - (Z j ∘ r s)) (X s z))))

def hitTerm (e : ι → E) (α : List ι) (i l : ι) (a v : E → ℝ) (x : E) :=
  Commutator.oneDirection (Commutator.directional e) α a
    (Commutator.directional e l v) i x

def timeTerm (e : ι → E) (t : ι) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (q r : E → F) (x : E) :=
  ∑ j, if ν j = t then (α.count t : ℝ) * Commutator.directional e t (A j ∘ q) x *
    mixed e α ((Z j ∘ q) - (Z j ∘ r)) x else 0

omit [Fintype ι] in
theorem timeTerm_continuous (e : ι → E) (t : ι) (ν : τ → ι) (α : List ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    {u v : E → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Continuous (timeTerm e t ν α A Z u v) := by
  refine continuous_finset_sum _ ?_
  intro j _
  by_cases hj : ν j = t
  · simp only [if_pos hj]
    exact (continuous_const.mul ((Commutator.smooth_rules e).stable t
      ((hA j).comp hu)).continuous).mul
      (smooth e α (((Z j).contDiff.comp hu).sub ((Z j).contDiff.comp hv))).continuous
  · simp only [if_neg hj]
    exact continuous_const

theorem split_time (e : ι → E) (t l : ι) (α : List ι) (a : E → ℝ) {v : E → ℝ}
    (hv : ContDiff ℝ ∞ v) (x : E) :
    (∑ i, if i = t ∧ l = t then 0 else -hitTerm e α i l a v x) =
      -(∑ i, hitTerm e α i l a v x) +
        (if l = t then (α.count t : ℝ) * Commutator.directional e t a x * mixed e α v x else 0) := by
  by_cases hl : l = t
  · subst l
    have ht : hitTerm e α t t a v x =
        (α.count t : ℝ) * Commutator.directional e t a x * mixed e α v x := by
      have h₁ := Singleton.time_hit e α t a hv x
      rw [neg_mul,neg_mul] at h₁
      exact neg_injective h₁
    simp only [and_true, if_true]
    rw [← ht, ← Finset.add_sum_erase _ (fun i => hitTerm e α i t a v x) (Finset.mem_univ t)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), if_pos rfl, zero_add]
    have hh : (∑ i ∈ Finset.univ.erase t, if i = t then (0:ℝ) else -hitTerm e α i t a v x) =
        ∑ i ∈ Finset.univ.erase t, -hitTerm e α i t a v x :=
      Finset.sum_congr rfl fun _ hi => if_neg (Finset.mem_erase.mp hi).1
    rw [hh, Finset.sum_neg_distrib]
    abel
  · simp [hl, Finset.sum_neg_distrib]

/-- No time derivative of a time coefficient is estimated by absolute
value. The count in timeTerm is the exact number of such derivatives. -/
theorem Data.first (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) (hB : 0 ≤ B)
    (hs : First m P d e t X q r ν α A Z B) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
      (fun s z => -(∑ j, ∑ i, hitTerm e α i (ν j) (A j ∘ q s)
        ((Z j ∘ q s) - (Z j ∘ r s)) (X s z)) +
        timeTerm e t ν α A Z (q s) (r s) (X s z)) := by
  let H (j : τ) (i : ι) (s : T) (z : Ω) :=
    hitTerm e α i (ν j) (A j ∘ q s) ((Z j ∘ q s) - (Z j ∘ r s)) (X s z)
  let v (j : τ) (i : ι) (s : T) (z : Ω) := if i = t ∧ ν j = t then (0:ℝ) else -H j i s z
  have hw (s : T) := (Selection.adjusted_pos P d N (α.count t) (-3/10) s).le
  have one (j : τ) (i : ι) : Control m (Selection.flat P)
      (Selection.adjusted P d N (α.count t) (-3/10)) (v j i) := by
    by_cases hit : i = t ∧ ν j = t
    · exact (Control.zero m (Selection.flat P) _ (E := ℝ)).of_eq fun _ _ => if_pos hit
    by_cases hi : i ∈ α
    · have hτ : i = t → ν j ≠ t := fun he hj => hit ⟨he,hj⟩
      have hc : Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
          (H j i) := by
        rcases hs j i hi hτ with h1 | ⟨hd,h2 | h3⟩
        · exact h.hit_count (hA j) (Z j) hn htop hi hτ hB (Or.inl h1)
        · exact h.hit_count (hA j) (Z j) hn htop hi hτ hB (Or.inr ⟨hd,h2⟩)
        · rw [hn] at h3
          refine h3.scale (mul_nonneg (Nat.cast_nonneg (α.count i)) hB) ?_
          intro s z
          unfold H hitTerm
          rw [Commutator.oneDirection, Pi.smul_apply, nsmul_eq_mul, norm_mul,
            Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Pi.mul_apply, norm_mul,
            mul_assoc (α.count i : ℝ) B]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hd s z) (norm_nonneg _)) (Nat.cast_nonneg _)
      refine hc.mono ?_
      intro s z
      rw [show v j i s z = -H j i s z from if_neg hit, norm_neg]
    · refine (Control.zero m (Selection.flat P) _ (E := ℝ)).of_eq ?_
      intro s z
      simp [v,hit,H,hitTerm,Commutator.oneDirection,List.count_eq_zero_of_not_mem hi]
  have tot := Control.sum (m := m) (P := Selection.flat P) Finset.univ
    (fun j s z => ∑ i, v j i s z) hw
    (fun j _ => Control.sum Finset.univ (v j) hw fun i _ => one j i)
  refine tot.of_eq ?_
  intro s z
  unfold timeTerm
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (split_time e t (ν j) α (A j ∘ q s)
      (((Z j).contDiff.comp (h.state s)).sub ((Z j).contDiff.comp (h.ref s))) (X s z)).symm

end
end Cusp.Composition
