import EntryControl
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smooth maps on a compact range of physical values

The line segment between two values need not lie in the coefficient
domain. We bound the difference quotient on the product of the compact
range with itself. Near a diagonal point we use a single neighborhood
of differentiability. Off the diagonal we use continuity.
-/
namespace Cusp.Entry
open Set Filter
open scoped ContDiff Topology

variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Set E} {w : E → F}

theorem compact_lipschitz (hb : IsCompact B) (hw : ∀ z ∈ B, ContDiffAt ℝ 1 w z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ B ×ˢ B, dist (w p.1) (w p.2) ≤ L * dist p.1 p.2 := by
  refine (hb.prod hb).induction_on (p := fun S => ∃ L : ℝ, 0 ≤ L ∧
    ∀ p ∈ S, dist (w p.1) (w p.2) ≤ L * dist p.1 p.2) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun _ hi => False.elim hi⟩
  · rintro S T hST ⟨L,hL,est⟩
    exact ⟨L,hL,fun p hp => est p (hST hp)⟩
  · rintro S T ⟨C,hC,s⟩ ⟨D,_,t⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    rintro p (hp | hp)
    · exact (s p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · exact (t p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ B at hx
    change y ∈ B at hy
    by_cases he : x = y
    · subst y
      obtain ⟨L,U,hU,hlip⟩ := (hw x hx).exists_lipschitzOnWith
      exact ⟨U ×ˢ U, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU), L, L.coe_nonneg,
        fun p hp => hlip.dist_le_mul _ hp.1 _ hp.2⟩
    · let L := (dist (w x) (w y) + 1) / dist x y
      have hd := dist_pos.mpr he
      have hL : 0 ≤ L := div_nonneg (add_nonneg dist_nonneg zero_le_one) hd.le
      have hc : ContinuousAt (fun p : E × E =>
          L * dist p.1 p.2 - dist (w p.1) (w p.2)) (x,y) :=
        (continuousAt_const.mul (continuousAt_fst.dist continuousAt_snd)).sub
          (((hw x hx).continuousAt.comp continuousAt_fst).dist
            ((hw y hy).continuousAt.comp continuousAt_snd))
      have hp : 0 < L * dist x y - dist (w x) (w y) := by
        unfold L
        rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel_left]
        exact zero_lt_one
      refine ⟨{p | 0 < L * dist p.1 p.2 - dist (w p.1) (w p.2)},
        mem_nhdsWithin_of_mem_nhds (hc (Ioi_mem_nhds hp)), L, hL, ?_⟩
      exact fun _ h => (sub_pos.mp h).le

variable {δ : I → ℝ} {K : ℕ} {f g : I → E}

theorem Control.comp (h : Control δ K 0 f g) (hb : IsCompact B)
    (hf : ∀ i, f i ∈ B) (hg : ∀ i, g i ∈ B) (hw : ∀ z ∈ B, ContDiffAt ℝ ∞ w z) :
    Control δ K 0 (fun i => w (f i)) (fun i => w (g i)) := by
  obtain ⟨C,hC,est⟩ := h
  obtain ⟨L,hL,lip⟩ := compact_lipschitz (w := w) hb (fun z hz => (hw z hz).of_le (by simp))
  have hc : ContinuousOn w B := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  obtain ⟨M,bdd⟩ := hb.exists_bound_of_continuousOn hc
  refine ⟨max M (L*C),(mul_nonneg hL hC).trans (le_max_right _ _),?_⟩
  intro i
  refine ⟨(bdd _ (hg i)).trans (le_max_left _ _),
    fun _ => (bdd _ (hf i)).trans (le_max_left _ _),?_⟩
  have hd : dist (w (f i)) (w (g i)) ≤ L * dist (f i) (g i) :=
    lip (f i, g i) ⟨hf i, hg i⟩
  rw [dist_eq_norm,dist_eq_norm] at hd
  refine (hd.trans (mul_le_mul_of_nonneg_left (est i).2.2 hL)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end Cusp.Entry
