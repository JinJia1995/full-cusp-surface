import Dissipation

/-!
# Closing the two temporary inequalities on a regular interval

The supremum of the low derivatives need only be continuous. The
differential inequalities are imposed on the individual evaluations.
No differentiability of a maximizing label or of the supremum is used.
-/
namespace Cusp.Continuation
open Set
noncomputable section

variable {a b c : ℝ} {μ : ℝ → ℝ}

/-- A first zero exists if a continuous function goes from negative to nonnegative.
An improvement on every closed prefix excludes that zero. -/
theorem first_contact {g : ℝ → ℝ} (cg : ContinuousOn g (Icc a b)) (ha : g a < 0)
    (step : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, g s ≤ 0) → g t < 0) :
    ∀ t ∈ Icc a b, g t < 0 := by
  intro t ht
  by_contra! ht'
  have root (s : ℝ) (hs : s ∈ Icc a b) (hg : 0 ≤ g s) :
      ∃ z ∈ Icc a s, g z = 0 :=
    intermediate_value_Icc hs.1 (cg.mono (Icc_subset_Icc_right hs.2)) ⟨ha.le,hg⟩
  let Z := g ⁻¹' ({0} : Set ℝ) ∩ Icc a b
  have hz : IsCompact Z := by
    obtain ⟨U,hU,eq⟩ := continuousOn_iff_isClosed.mp cg {0} isClosed_singleton
    unfold Z
    rw [eq]
    exact isCompact_Icc.inter_left hU
  obtain ⟨z,hz',ez⟩ := root t ht ht'
  have hn : Z.Nonempty := ⟨z,ez,hz'.1,hz'.2.trans ht.2⟩
  obtain ⟨u,hu,hmin⟩ := hz.exists_isLeast hn
  have eu : g u = 0 := hu.1
  have strict := step u hu.2 (by
    intro s hs
    by_contra! h
    obtain ⟨v,hv,ev⟩ := root s ⟨hs.1,hs.2.trans hu.2.2⟩ h.le
    have huv := hmin (show v ∈ Z from ⟨ev,hv.1,hv.2.trans (hs.2.trans hu.2.2)⟩)
    have es := le_antisymm hs.2 (huv.trans hv.2)
    exact h.ne (by rw [es,eu]))
  exact strict.ne eu

/-- The lower-order modulus retains the difference of the two square roots. -/
theorem half_increment {u : ℝ → ℝ} {K : ℝ}
    (w : Time.Clock μ a b c) (hk : 0 ≤ K) (cu : ContinuousOn u (Icc a b))
    (du : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt u d (Ici t) t ∧
      |d| ≤ K * μ t ^ (-(1:ℝ)/2)) :
    |u b - u a| ≤ (2*K/c) * (Real.sqrt (μ a) - Real.sqrt (μ b)) := by
  have hs : (1:ℝ)/2 < 1 := by norm_num
  have hp (r : ℝ) : Time.potential (1/2) K c r = (2*K/c) * Real.sqrt r := by
    unfold Time.potential
    rw [show 1 - (1:ℝ)/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    have hc := w.rate
    congr 1
    field_simp
    ring
  have up := Time.additive w hs hk cu (by
    intro t ht
    obtain ⟨d,h,h'⟩ := du t ht
    exact ⟨d,h,by simpa only [neg_div] using (le_abs_self d).trans h'⟩)
  have lo := Time.additive w hs hk cu.neg (by
    intro t ht
    obtain ⟨d,h,h'⟩ := du t ht
    exact ⟨-d,h.neg,by simpa only [neg_div] using (neg_le_abs d).trans h'⟩)
  change -u b - -u a ≤ _ at lo
  rw [hp,hp,← mul_sub] at lo up
  exact abs_le.mpr ⟨by linarith only [lo],up⟩

/-- The right side tends to zero with the length of the interval even when
the spacing at the right endpoint tends to zero. -/
theorem half_holder {u : ℝ → ℝ} {K L : ℝ}
    (w : Time.Clock μ a b c) (hk : 0 ≤ K) (cu : ContinuousOn u (Icc a b))
    (du : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt u d (Ici t) t ∧
      |d| ≤ K * μ t ^ (-(1:ℝ)/2))
    (lip : μ a - μ b ≤ L * (b-a)) :
    |u b - u a| ≤ (2*K/c) * Real.sqrt (L * (b-a)) := by
  have ha := w.pos a (left_mem_Icc.mpr w.ordered)
  have hb := w.pos b (right_mem_Icc.mpr w.ordered)
  have hd : Real.sqrt (μ a) - Real.sqrt (μ b) ≤ Real.sqrt (L * (b-a)) := by
    by_cases h : Real.sqrt (μ a) ≤ Real.sqrt (μ b)
    · exact (sub_nonpos.mpr h).trans (Real.sqrt_nonneg _)
    have hh := mul_nonneg (Real.sqrt_nonneg (μ b)) (sub_nonneg.mpr (le_of_not_ge h))
    have hs : (Real.sqrt (μ a) - Real.sqrt (μ b))^2 ≤ L * (b-a) := by
      nlinarith only [hh,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,lip]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hs)
  exact (half_increment w hk cu du).trans
    (mul_le_mul_of_nonneg_left hd (div_nonneg (by positivity) w.rate.le))

/-- The estimates on the right are required only as long as both temporary
inequalities hold. U may be indexed by the derivative, the label and a
linear functional on its target. In particular there is no finiteness
assumption on the set of evaluations. -/
theorem close {κ : Type*} (F H μ : ℝ → ℝ) (U : κ → ℝ → ℝ)
    {r R L I : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (sF : R ≤ 1/2) (sH : I + 2*(L*R)/c ≤ r/2)
    (cf : ContinuousOn F (Icc a b)) (ch : ContinuousOn H (Icc a b))
    (fa : |F a| < 1) (ha : H a < r) (ua : ∀ k, |U k a| ≤ I)
    (cu : ∀ k, ContinuousOn (U k) (Icc a b))
    (env : ∀ t ∈ Icc a b, ∀ C, (∀ k, |U k t| ≤ C) → H t ≤ C)
    (est : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, |F s| ≤ 1 ∧ H s ≤ r) →
      Time.Clock μ a t c ∧ (F t)^2 ≤ R^2 ∧
      ∀ k, ∀ s ∈ Ico a t, ∃ d, HasDerivWithinAt (U k) d (Ici s) s ∧
        |d| ≤ L * |F s| * μ s ^ (-(1:ℝ)/2)) :
    ∀ t ∈ Icc a b, |F t| ≤ R ∧ H t ≤ I + 2*(L*R)/c := by
  let g := fun t => max (|F t| - 1) (H t - r)
  have cg : ContinuousOn g (Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    have cf' := continuousOn_iff_continuous_restrict.mp cf
    have ch' := continuousOn_iff_continuous_restrict.mp ch
    exact (cf'.abs.sub (continuous_const (y := (1:ℝ)))).max
      (ch'.sub (continuous_const (y := r)))
  have init : g a < 0 := max_lt (sub_neg.mpr fa) (sub_neg.mpr ha)
  have better (t : ℝ) (ht : t ∈ Icc a b) (h : ∀ s ∈ Icc a t, g s ≤ 0) :
      |F t| ≤ R ∧ H t ≤ I + 2*(L*R)/c := by
    have restrict (s : ℝ) (hs : s ∈ Icc a t) :=
      est s ⟨hs.1,hs.2.trans ht.2⟩ (fun v hv => by
        have hv' := max_le_iff.mp (h v ⟨hv.1,hv.2.trans hs.2⟩)
        exact ⟨sub_nonpos.mp hv'.1,sub_nonpos.mp hv'.2⟩)
    have small (s : ℝ) (hs : s ∈ Icc a t) : |F s| ≤ R := by
      have hsq := (restrict s hs).2.1
      nlinarith only [hsq,sq_abs (F s),hR,abs_nonneg (F s)]
    obtain ⟨w,_,du⟩ := restrict t ⟨ht.1,le_rfl⟩
    refine ⟨small t ⟨ht.1,le_rfl⟩,env t ht _ ?_⟩
    intro k
    have hi := Time.lowOrder w (mul_nonneg hL hR)
      ((cu k).mono (Icc_subset_Icc_right ht.2)) (by
        intro s hs
        obtain ⟨d,hd,hb⟩ := du k s hs
        have hs' := Ico_subset_Icc_self hs
        exact ⟨d,hd,hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (small s hs') hL)
          (Real.rpow_nonneg (w.pos s hs').le _))⟩)
    calc
      |U k t| = |U k a + (U k t - U k a)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ua k) hi)
  have good := first_contact cg init (by
    intro t ht h
    obtain ⟨hf,hh⟩ := better t ht h
    exact max_lt (sub_neg.mpr (by linarith)) (sub_neg.mpr (by linarith)))
  intro t ht
  exact better t ht fun s hs => (good s ⟨hs.1,hs.2.trans ht.2⟩).le

end
end Cusp.Continuation
