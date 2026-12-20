import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

namespace Cusp.TerminalUpgrade

open Set

/-- At a first singular point the gradient norm is unbounded in every backward
space-time neighborhood, not just at a single point of a time slice. -/
def GradientSingular {X : Type*} [MetricSpace X]
    (g : ℝ → X → ℝ) (T : ℝ) (x : X) : Prop :=
  ∀ r > 0, ∀ δ > 0, ∀ B : ℝ, ∃ t ∈ Ioo (T - δ) T,
    ∃ y, dist y x < r ∧ B < g t y

/-- A label chart whose terminal spacing is positive off its zero set
detects all gradient singularities, provided the complement of the chart
has a uniform gradient bound. -/
theorem gradientSingular_iff {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [MetricSpace X] {T : ℝ} {F : ℝ → A → X} {F₀ : A → X}
    {J : ℝ → A → ℝ} {J₀ : A → ℝ} {g : ℝ → X → ℝ}
    {d c C Bout : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 ≤ C)
    (hf : Continuous F₀) (hj : Continuous J₀) (hn : ∀ a, 0 ≤ J₀ a)
    (convF : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ a,
        dist (F t a) (F₀ a) < ε)
    (convJ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ a,
        |J t a - J₀ a| < ε)
    (pos : ∀ t ∈ Ioo (T-d) T, ∀ a, 0 < J t a)
    (upper : ∀ t ∈ Ioo (T-d) T, ∀ a, g t (F t a) ≤ C / J t a)
    (lower : ∀ t ∈ Ioo (T-d) T, ∀ a, J₀ a = 0 → c / J t a ≤ g t (F t a))
    (out : ∀ t ∈ Ioo (T-d) T, ∀ x, x ∉ range (F t) → g t x ≤ Bout)
    (x : X) :
    GradientSingular g T x ↔ ∃ a, J₀ a = 0 ∧ F₀ a = x := by
  constructor
  · intro singular
    by_contra! no
    have hsum : Continuous (fun a => J₀ a + dist (F₀ a) x) :=
      hj.add (hf.dist continuous_const)
    have hp : ∀ a, 0 < J₀ a + dist (F₀ a) x := by
      intro a
      by_cases h : J₀ a = 0
      · -- Work in a metric space to distinguish unequal points.
        rw [h, zero_add]
        exact dist_pos.mpr (no a h)
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hn a) (Ne.symm h)) dist_nonneg
    obtain ⟨η, hη, hbound⟩ : ∃ η > 0, ∀ a, η ≤ J₀ a + dist (F₀ a) x := by
      cases isEmpty_or_nonempty A with
      | inl h => exact ⟨1, one_pos, fun a => (h.false a).elim⟩
      | inr h =>
        obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hsum.continuousOn
        exact ⟨_, hp a, fun z => ha (mem_univ z)⟩
    obtain ⟨δF,hδF,hF⟩ := convF (η/4) (by positivity)
    obtain ⟨δJ,hδJ,hJ⟩ := convJ (η/4) (by positivity)
    let δ := min d (min δF δJ)
    have hδ : 0 < δ := lt_min hd (lt_min hδF hδJ)
    obtain ⟨t,ht,y,hy,hgy⟩ := singular (η/4) (by positivity) δ hδ (max Bout (4*C/η))
    have htd : t ∈ Ioo (T-d) T := ⟨by dsimp [δ] at ht; linarith [min_le_left d (min δF δJ), ht.1],ht.2⟩
    have htF : t ∈ Ioo (T-δF) T :=
      ⟨by dsimp [δ] at ht; linarith [(min_le_left d (min δF δJ)).trans (le_refl _),
        (min_le_right d (min δF δJ)).trans (min_le_left δF δJ), ht.1],ht.2⟩
    have htJ : t ∈ Ioo (T-δJ) T :=
      ⟨by dsimp [δ] at ht; linarith [(min_le_right d (min δF δJ)).trans (min_le_right δF δJ), ht.1],ht.2⟩
    by_cases hin : y ∈ range (F t)
    · obtain ⟨a,rfl⟩ := hin
      have hnear : dist (F₀ a) x < η/2 := by
        have tri := dist_triangle (F₀ a) (F t a) x
        rw [dist_comm (F₀ a) (F t a)] at tri
        linarith [hF t htF a]
      have hJlo : η/4 ≤ J t a := by
        linarith [hbound a, (abs_lt.mp (hJ t htJ a)).1]
      have hb : g t (F t a) ≤ 4*C/η := by
        calc
          _ ≤ C / J t a := upper t htd a
          _ ≤ C / (η/4) := div_le_div_of_nonneg_left hC (by positivity) hJlo
          _ = _ := by ring
      exact (not_lt_of_ge (hb.trans (le_max_right _ _))) hgy
    · exact (not_lt_of_ge ((out t htd y hin).trans (le_max_left _ _))) hgy
  · rintro ⟨a,ha,rfl⟩ r hr δ hδ B
    obtain ⟨δF,hδF,hF⟩ := convF r hr
    let ε := c / (max B 0 + 1)
    have he : 0 < ε := div_pos hc (by positivity)
    obtain ⟨δJ,hδJ,hJ⟩ := convJ ε he
    let w := min d (min δ (min δF δJ))
    have hw : 0 < w := lt_min hd (lt_min hδ (lt_min hδF hδJ))
    have pick (v : ℝ) (h : w ≤ v) : T-w/2 ∈ Ioo (T-v) T :=
      ⟨by linarith, by linarith⟩
    have hwd : w ≤ d := min_le_left _ _
    have hwδ : w ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hwF : w ≤ δF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hwJ : w ≤ δJ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let t := T - w/2
    refine ⟨t,pick δ hwδ,F t a,hF t (pick δF hwF) a,?_⟩
    have hp := pos t (pick d hwd) a
    have hsmall : J t a < ε := by simpa [ha,abs_of_pos hp] using hJ t (pick δJ hwJ) a
    have hgt : max B 0 + 1 < c / J t a := by
      apply (lt_div_iff₀ hp).2
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < max B 0 + 1)).1 hsmall
    exact ((le_max_left B 0).trans_lt (by linarith [hgt])).trans_le (lower t (pick d hwd) a ha)

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.gradientSingular_iff
