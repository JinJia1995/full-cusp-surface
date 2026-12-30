import MHDFourCusp.EntryWindow

/-!
# Successive gains along the nonlinear characteristics

If two labels of different families both lie in [-D,D] at a point, then
δ t ≤ 2D. Since each label differs from x by at most 2t, all labels there
have size at most D(1+8/δ). Thus at any point of a ray whose own label
exceeds this radius in modulus, at most one family can fail the preceding
weak estimate. Its identity may change from point to point.

The marked factor in every commuted source comes from a different family.
Integration on the fixed time interval gains one full power of ε. There
is no Taylor expansion in ε and no loss of derivatives in the iteration.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below)
open PlaneRays (Background Gap Entrance α X event)
open scoped ContDiff
noncomputable section

def radius (δ : ℝ) (p : ℕ) := (1 + 8/δ)^(p-2)

def cost (M C τ : ℝ) (p : ℕ) := 2*M*(C*(2*M)*τ)^(p-1)

variable {T : ℝ → ℝ} {K : Set State} {U : Wall.Field State}
  {b τ M C ε δ A : ℝ} {N n : ℕ} {p : Point} {i j : Family}

theorem radius_one (hd : 0 < δ) (n : ℕ) : 1 ≤ radius δ n :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem radius_succ (δ : ℝ) (hn : 2 ≤ n) :
    radius δ (n+1) = radius δ n * (1+8/δ) := by
  unfold radius
  rw [show n+1-2 = n-2+1 by omega,pow_succ]

theorem drift (h : Background T U b K) (hp : Below T p) (j : Family) :
    |p.2 - α U j p| ≤ 2*p.1 := by
  have hd := (h.velocity j).cone hp (left_mem_Icc.mpr hp.1)
  have e := hd.2
  change |PlaneFlow.ray (PlaneRays.speed U j) p 0-p.2| ≤ 2*(p.1-0) at e
  rw [(h.velocity j).initial hp,abs_sub_comm,sub_zero] at e
  exact e

theorem another (j : Family) : ∃ i, j ≠ i := by
  by_cases e : j = .leftFast
  · exact ⟨.rightFast,by rw [e]; decide⟩
  · exact ⟨.leftFast,e⟩

theorem unique_large (h : Background T U b K) (hp : Below T p)
    (hg : Gap K δ) (hd : 0 < δ) (hj : A*(1+8/δ) < |α U j p|) :
    ∃ i, j ≠ i ∧ ∀ k, k ≠ i → A < |α U k p| := by
  have hA : A < |α U j p| := by
    rcases le_or_gt 0 A with l|l
    · exact (le_mul_of_one_le_right l (le_add_of_nonneg_right (by positivity))).trans_lt hj
    · exact l.trans_le (abs_nonneg _)
  by_cases has : ∃ i, |α U i p| ≤ A
  · obtain ⟨i,hi⟩ := has
    have hne : j ≠ i := by rintro rfl; exact not_le_of_gt hA hi
    refine ⟨i,hne,fun k hk => ?_⟩
    apply lt_of_not_ge
    intro hsmall
    have htime : -2 * A + δ * p.1 ≤ 0 := by
      rcases lt_or_gt_of_ne hk with l|l
      · exact h.strip_order hg l hp hsmall hi
      · exact h.strip_order hg l hp hi hsmall
    have lim : p.1 ≤ 2*A/δ := (le_div_iff₀ hd).mpr (by linarith)
    have a := abs_sub_le (α U j p) p.2 (α U i p)
    rw [abs_sub_comm (α U j p) p.2] at a
    have e := abs_sub_le (α U j p) (α U i p) 0
    rw [sub_zero,sub_zero] at e
    have mul : A*(1+8/δ) = A + 4*(2*A/δ) := by ring
    linarith only [drift h hp j,drift h hp i,lim,a,e,mul,hi,hj]
  · push_neg at has
    obtain ⟨i,hi⟩ := another j
    exact ⟨i,hi,fun k _ => has k⟩

namespace Window
variable (h : Window T K U b N τ M C ε)
include h

theorem cost_pos (n : ℕ) : 0 < cost M C τ n := by
  have hm := h.init.pos
  have hc := h.costs.pos
  have ht := h.time
  unfold cost
  positivity

theorem exterior (hg : Gap K δ) (hd : 0 < δ) (hn : 1 ≤ n)
    (hp : Below T p) (ht : p.1 ≤ τ) (hj : radius δ n < |α U j p|)
    (m : ℕ) (hm : m ≤ N) :
    |spatial mhd j m U p| ≤ cost M C τ n * ε^n := by
  induction n generalizing p j m with
  | zero => omega
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      simpa [cost] using h.all hp ht j m hm
    have hn' : 1 ≤ n := by omega
    have h₁ := (radius_one hd (n+1)).trans_lt hj
    have bnd (s) (hs : s ∈ Ico 0 p.1) :
        |D mhd j (spatial mhd j m) U (event U j p s)| ≤
          C*(cost M C τ n * ε^n)*(2*M*ε) := by
      have hy := h.bg.event_below j hp (Ico_subset_Icc_self hs)
      have time : (event U j p s).1 ≤ τ := hs.2.le.trans ht
      have exists_weak : ∃ i, j ≠ i ∧ Others i U N (event U j p s) (cost M C τ n * ε^n) := by
        by_cases h₁ : n = 1
        · obtain ⟨i,hji⟩ := another j
          refine ⟨i,hji,fun k _ l hl => ?_⟩
          simpa [h₁,cost] using h.all hy time k l hl
        have large : radius δ n*(1+8/δ) < |α U j (event U j p s)| := by
          rw [h.bg.own_label j hp (Ico_subset_Icc_self hs),← radius_succ δ (by omega : 2 ≤ n)]
          exact hj
        obtain ⟨i,hji,other⟩ := unique_large h.bg hy hg hd large
        exact ⟨i,hji,fun k hk l hl => ih hn' hy time (other k hk) l hl⟩
      obtain ⟨i,hji,small⟩ := exists_weak
      exact (h.costs.weak _ _ (regular h.bg hy) (h.bg.states _ hy) _ h.rpos h.unit
        (h.all hy time) i _ (mul_nonneg (h.cost_pos _).le (pow_nonneg h.pos.le _))
        small j hji m hm).1
    have e := h.integrate hp j m bnd
    rw [init_out j m (ε,α U j p) h₁,mul_zero,sub_zero] at e
    have hc := h.costs.pos
    have hr := h.rpos
    have hv := h.cost_pos n
    have he := h.pos
    refine (e.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
    unfold cost
    rw [show n+1-1 = n-1+1 by omega,pow_succ,pow_succ]
    ring

end Window

theorem chart (h : Background T U b K) (hp : Below T p) (i : Family) :
    Chart mhd i U (X U i) (Bootstrap.q (α U) i p) := by
  have hr : Regular mhd U (Interaction.graph (X U i) (Bootstrap.q (α U) i p)) := by
    rw [show Interaction.graph (X U i) (Bootstrap.q (α U) i p) = p from h.event_end i hp]
    exact regular h hp
  have hc := h.characteristic i hp
  have hd := (Interaction.graph_hasFDerivAt hc.diff).continuousAt
  filter_upwards [hd.eventually hr.near,hc.near] with y hy hy'
  exact ⟨hy'.diff,hy,hy'.flow.self_of_nhds⟩

theorem Window.incoming (h : Window T K U b N τ M C ε) (e : Entrance K τ A δ)
    (hn : 1 ≤ n) (ha : radius δ n < A) (hp : Below T p) (ht : p.1 = τ)
    (hi : |α U i p| ≤ A) (hj : j ≠ i) (m : ℕ) (hm : m ≤ N) :
    |Bootstrap.W U (X U) (α U) i j m p| ≤ C*(cost M C τ n * ε^n) := by
  have other : Others i U N p (cost M C τ n * ε^n) := by
    intro k hk l hl
    have hlarge : A < |α U k p| :=
      lt_of_not_ge fun he => hk (h.bg.separated e hp ht.ge he hi)
    exact h.exterior e.gap e.pos hn hp ht.le (ha.trans hlarge) l hl
  have bnd := h.costs.weak _ _ (regular h.bg hp) (h.bg.states _ hp) _ h.rpos h.unit
    (h.all hp ht.le) i _ (mul_nonneg (h.cost_pos _).le (pow_nonneg h.pos.le _))
    other j hj m hm
  rw [Bootstrap.W,chart_identity (chart h.bg hp i),
    show Interaction.graph (X U i) (Bootstrap.q (α U) i p) = p from h.bg.event_end i hp]
  exact bnd.2

end
end MHDFourCusp.Entry

