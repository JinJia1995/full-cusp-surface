import MHDFourCusp.GeneralWindow

/-!
# Successive gains for any support radius

On a fixed time interval the initial support radius R multiplies the
geometric radius from EntryGain. The same lower gap controls every
crossing, so only the aperture and the entrance time change with R.
-/

set_option autoImplicit false
set_option maxHeartbeats 490000
namespace MHDFourCusp.MHD.General
open Filter Set Topology Wall
open Entry (cost radius radius_one radius_succ another unique_large regular Others chart)
open PlaneFlow (Below)
open PlaneRays (Background Gap Entrance α X event)
open scoped ContDiff
noncomputable section

variable {T : ℝ → ℝ} {K : Set State} {U : Wall.Field State}
  {b τ M C ε δ A R : ℝ} {φ : ℝ → State} {N n : ℕ} {p : Point} {i j : Family}

namespace Window
variable (h : Window T K U b φ R N τ M C ε)
include h

theorem cost_pos (n : ℕ) : 0 < cost M C τ n := by
  have hm := h.bound
  have hc := h.costs.pos
  have ht := h.time
  unfold cost
  positivity

theorem exterior (hr₀ : 0 ≤ R) (hg : Gap K δ) (hd : 0 < δ) (hn : 1 ≤ n)
    (hp : Below T p) (ht : p.1 ≤ τ) (hj : R * radius δ n < |α U j p|)
    (m : ℕ) (hm : m ≤ N) :
    |spatial mhd j m U p| ≤ cost M C τ n * ε^n := by
  induction n generalizing p j m with
  | zero => omega
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      simpa [cost] using h.all hp ht j m hm
    have hn' : 1 ≤ n := by omega
    have h₁ := (le_mul_of_one_le_right hr₀ (radius_one hd (n+1))).trans_lt hj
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
        have large : R * radius δ n*(1+8/δ) < |α U j (event U j p s)| := by
          rw [h.bg.own_label j hp (Ico_subset_Icc_self hs),mul_assoc,← radius_succ δ (by omega : 2 ≤ n)]
          exact hj
        obtain ⟨i,hji,other⟩ := unique_large h.bg hy hg hd large
        exact ⟨i,hji,fun k hk l hl => ih hn' hy time (other k hk) l hl⟩
      obtain ⟨i,hji,small⟩ := exists_weak
      exact (h.costs.weak _ _ (regular h.bg hy) (h.bg.states _ hy) _ h.rpos h.unit
        (h.all hy time) i _ (mul_nonneg (h.cost_pos _).le (pow_nonneg h.pos.le _))
        small j hji m hm).1
    have e := h.integrate hp j m bnd
    rw [(h.jets j m hm _).2.2.2.2 h₁,sub_zero] at e
    have hc := h.costs.pos
    have hr := h.rpos
    have hv := h.cost_pos n
    have he := h.pos
    refine (e.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
    unfold cost
    rw [show n+1-1 = n-1+1 by omega,pow_succ,pow_succ]
    ring

end Window

theorem Window.incoming (h : Window T K U b φ R N τ M C ε) (e : Entrance K τ A δ)
    (hr₀ : 0 ≤ R) (hn : 1 ≤ n) (ha : R * radius δ n < A) (hp : Below T p) (ht : p.1 = τ)
    (hi : |α U i p| ≤ A) (hj : j ≠ i) (m : ℕ) (hm : m ≤ N) :
    |Bootstrap.W U (X U) (α U) i j m p| ≤ C*(cost M C τ n * ε^n) := by
  have other : Others i U N p (cost M C τ n * ε^n) := by
    intro k hk l hl
    have hlarge : A < |α U k p| :=
      lt_of_not_ge fun he => hk (h.bg.separated e hp ht.ge he hi)
    exact h.exterior hr₀ e.gap e.pos hn hp ht.le (ha.trans hlarge) l hl
  have bnd := h.costs.weak _ _ (regular h.bg hp) (h.bg.states _ hp) _ h.rpos h.unit
    (h.all hp ht.le) i _ (mul_nonneg (h.cost_pos _).le (pow_nonneg h.pos.le _))
    other j hj m hm
  rw [Bootstrap.W,chart_identity (chart h.bg hp i),
    show Interaction.graph (X U i) (Bootstrap.q (α U) i p) = p from h.bg.event_end i hp]
  exact bnd.2

end
end MHDFourCusp.MHD.General

#print axioms MHDFourCusp.MHD.General.Window.incoming

