import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integration on the strip (Section 9)

At fixed time write the local balance as `rate + div P = source`.
A rectangular period cell has one distinguished coordinate `j` (the label).
Only the normal component of the flux through each pair of transverse faces
must agree. On the two label faces the cutoff vanishes. The proof integrates
over the entire cell, with no boundary term at an interior label.
-/

namespace Cusp.Strip

open Set MeasureTheory

section Interval

variable {a b : ℝ} {χ χ' P P' : ℝ → ℝ}

/-- Cancellation of a periodic derivative on a transverse coordinate line. -/
theorem transverse_integral_zero
    (hP : ∀ y ∈ uIcc a b, HasDerivAt P (P' y) y)
    (hi : IntervalIntegrable P' volume a b) (hper : P b = P a) :
    (∫ y in a..b, P' y) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hi, hper, sub_self]

theorem cutoff_deriv {x : ℝ} (h : HasDerivAt χ (χ' x) x) :
    HasDerivAt (fun a => χ a ^ 2) (2 * χ x * χ' x) x := by
  simpa using h.pow 2

/-- The sign of the normal boundary correction, before transverse integration. -/
theorem integration_by_parts
    (hχ : ∀ x ∈ uIcc a b, HasDerivAt χ (χ' x) x)
    (hP : ∀ x ∈ uIcc a b, HasDerivAt P (P' x) x)
    (hiχ : IntervalIntegrable χ' volume a b) (hiP : IntervalIntegrable P' volume a b)
    (ha : χ a = 0) (hb : χ b = 0) :
    -(∫ x in a..b, χ x ^ 2 * P' x) = ∫ x in a..b, 2 * χ x * χ' x * P x := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => χ y ^ 2) (2 * χ x * χ' x) x :=
    fun x hx => cutoff_deriv (hχ x hx)
  have hi := hiχ.continuousOn_mul
    ((continuousOn_const (c := (2 : ℝ))).mul (HasDerivAt.continuousOn hχ))
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hd hP hi hiP]
  simp [ha, hb]

end Interval

section Cell

/-- The strip has one normal and n transverse coordinates. -/
abbrev Point (n : ℕ) := Fin (n + 1) → ℝ

variable {n : ℕ} {a b : Point n} {j : Fin (n + 1)}
    {χ χ' : ℝ → ℝ} {P : Point n → Point n}
    {DP : Point n → Point n →L[ℝ] Point n}

/-- Trace of the spatial derivative of the flux. -/
def divergence (D : Point n →L[ℝ] Point n) : ℝ :=
  ∑ i, D (Pi.single i 1) i

/-- The product rule singles out exactly the normal component of the flux. -/
theorem divergence_cutoff (j : Fin (n+1)) (x : Point n)
    (hχ : HasDerivAt χ (χ' (x j)) (x j)) (hP : HasFDerivAt P (DP x) x) :
    divergence (fderiv ℝ (fun y => χ (y j) ^ 2 • P y) x) =
      χ (x j) ^ 2 * divergence (DP x) + 2 * χ (x j) * χ' (x j) * P x j := by
  let pr : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hd : HasFDerivAt (fun y : Point n => χ (y j) ^ 2)
      ((2 * χ (x j) * χ' (x j)) • pr) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => χ t ^ 2) (f := ⇑pr) x
      (cutoff_deriv (x := pr x) hχ) pr.hasFDerivAt
  rw [(hd.smul hP).fderiv]
  simp only [divergence, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [pr]
  · intro i _ hij
    simp [pr, Pi.single_apply, Ne.symm hij]
  · simp

/-- Opposite transverse faces have the same flux. The label coordinate
does not move when one changes a transverse coordinate. -/
def TransversePeriodic (a b : Point n) (j : Fin (n + 1)) (P : Point n → Point n) : Prop :=
  ∀ i : Fin (n+1), i ≠ j → ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    P (i.insertNth (b i) y) i = P (i.insertNth (a i) y) i

theorem cutoff_faces (ha : χ (a j) = 0) (hb : χ (b j) = 0)
    (hp : TransversePeriodic a b j P) (i : Fin (n+1))
    (y : Fin n → ℝ) (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    (χ ((i.insertNth (b i) y : Point n) j) ^ 2 • P (i.insertNth (b i) y)) i =
    (χ ((i.insertNth (a i) y : Point n) j) ^ 2 • P (i.insertNth (a i) y)) i := by
  by_cases hij : i = j
  · subst j
    simp [ha, hb]
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    have eq : (i.insertNth (b i) y : Point n) j = (i.insertNth (a i) y : Point n) j := by
      rw [← hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rw [Pi.smul_apply, Pi.smul_apply, eq, hp i hij y hy]

/-- The divergence theorem on a period cell with matching face traces. -/
theorem integral_divergence_zero (hab : a ≤ b)
    (hP : ∀ x ∈ Icc a b, HasFDerivAt P (DP x) x)
    (hi : IntegrableOn (fun x => divergence (DP x)) (Icc a b))
    (hface : ∀ i : Fin (n+1), ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      P (i.insertNth (b i) y) i = P (i.insertNth (a i) y) i) :
    (∫ x in Icc a b, divergence (DP x)) = 0 := by
  have hc : ContinuousOn P (Icc a b) :=
    fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ (Set.pi univ fun i => Ioo (a i) (b i)) \ (∅ : Set (Point n)),
      HasFDerivAt P (DP x) x := by
    intro x hx
    exact hP x ⟨fun i => (hx.1 i (mem_univ i)).1.le, fun i => (hx.1 i (mem_univ i)).2.le⟩
  unfold divergence
  rw [integral_divergence_of_hasFDerivWithinAt_off_countable
    a b hab P DP ∅ countable_empty hc hd hi]
  apply Finset.sum_eq_zero
  intro i _
  exact sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc (hface i))


/-- Integrate the pointwise balance in all spatial variables at once.
Here `rate` denotes the time derivative of the density at a fixed time.
The term with χ' involves only the normal flux, even when the transverse
components are large. -/
theorem integrated_balance {rate source : Point n → ℝ}
    (hab : a ≤ b) (ha : χ (a j) = 0) (hb : χ (b j) = 0)
    (hχ : ∀ t ∈ Icc (a j) (b j), HasDerivAt χ (χ' t) t)
    (hcχ : ContinuousOn χ' (Icc (a j) (b j)))
    (hP : ∀ x ∈ Icc a b, HasFDerivAt P (DP x) x)
    (hp : TransversePeriodic a b j P)
    (hr : ContinuousOn rate (Icc a b)) (hs : ContinuousOn source (Icc a b))
    (hbal : ∀ x ∈ Icc a b, rate x + divergence (DP x) = source x) :
    (∫ x in Icc a b, χ (x j) ^ 2 * rate x) =
      (∫ x in Icc a b, χ (x j) ^ 2 * source x) +
      ∫ x in Icc a b, 2 * χ (x j) * χ' (x j) * P x j := by
  let Q : Point n → Point n := fun x => χ (x j) ^ 2 • P x
  let pr : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hm : MapsTo pr (Icc a b) (Icc (a j) (b j)) :=
    fun _ hx => ⟨hx.1 j, hx.2 j⟩
  have hQ : ∀ x ∈ Icc a b, HasFDerivAt Q (fderiv ℝ Q x) x := by
    intro x hx
    have hd := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => χ t ^ 2) (f := ⇑pr) x
      (cutoff_deriv (hχ (pr x) (hm hx))) pr.hasFDerivAt
    exact (hd.smul (hP x hx)).differentiableAt.hasFDerivAt
  have hc : ContinuousOn (fun x : Point n => χ (x j)) (Icc a b) :=
    (HasDerivAt.continuousOn hχ).comp pr.continuous.continuousOn hm
  have hc' : ContinuousOn (fun x : Point n => χ' (x j)) (Icc a b) :=
    hcχ.comp pr.continuous.continuousOn hm
  have hpn : ContinuousOn (fun x => P x j) (Icc a b) :=
    (continuous_apply j).comp_continuousOn
      (show ContinuousOn P (Icc a b) from
        fun x hx => (hP x hx).continuousAt.continuousWithinAt)
  have ir : IntegrableOn (fun x => χ (x j) ^ 2 * rate x) (Icc a b) :=
    ((hc.pow 2).mul hr).integrableOn_Icc
  have isrc : IntegrableOn (fun x => χ (x j) ^ 2 * source x) (Icc a b) :=
    ((hc.pow 2).mul hs).integrableOn_Icc
  have ie : IntegrableOn (fun x => 2 * χ (x j) * χ' (x j) * P x j) (Icc a b) :=
    (((continuousOn_const.mul hc).mul hc').mul hpn).integrableOn_Icc
  have eq : EqOn (fun x => divergence (fderiv ℝ Q x))
      (fun x => χ (x j) ^ 2 * source x + 2 * χ (x j) * χ' (x j) * P x j -
        χ (x j) ^ 2 * rate x) (Icc a b) := by
    intro x hx
    dsimp [Q]
    rw [divergence_cutoff j x (hχ _ (hm hx)) (hP x hx), ← hbal x hx]
    ring
  have iadd : IntegrableOn (fun x => χ (x j) ^ 2 * source x +
      2 * χ (x j) * χ' (x j) * P x j) (Icc a b) := isrc.add ie
  have isum : IntegrableOn (fun x => χ (x j) ^ 2 * source x +
      2 * χ (x j) * χ' (x j) * P x j - χ (x j) ^ 2 * rate x) (Icc a b) :=
    iadd.sub ir
  have hi : IntegrableOn (fun x => divergence (fderiv ℝ Q x)) (Icc a b) :=
    isum.congr_fun eq.symm measurableSet_Icc
  have hz := integral_divergence_zero hab hQ hi (cutoff_faces ha hb hp)
  rw [setIntegral_congr_fun measurableSet_Icc eq,
    integral_sub iadd ir, integral_add isrc ie] at hz
  exact (sub_eq_zero.mp hz).symm


/-- Only the collar `O` is charged for the cutoff error. The estimate on
the flux is needed solely where χ' is nonzero. In Section 9, E denotes the
sum of squared state and graph derivatives for one multi-index. -/
theorem collar_estimate {O : Set (Point n)} {E : Point n → ℝ} {K C : ℝ}
    (hO : MeasurableSet O) (hsub : O ⊆ Icc a b)
    (hsupp : ∀ x ∈ Icc a b, χ' (x j) ≠ 0 → x ∈ O)
    (hχ : ∀ x ∈ O, |χ (x j)| ≤ 1) (hχ' : ∀ x ∈ O, |χ' (x j)| ≤ K)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : ∀ x ∈ O, 0 ≤ E x)
    (hP : ∀ x ∈ O, χ' (x j) ≠ 0 → |P x j| ≤ C * E x)
    (hi : IntegrableOn (fun x => 2 * χ (x j) * χ' (x j) * P x j) O)
    (hiE : IntegrableOn E O) :
    |∫ x in Icc a b, 2 * χ (x j) * χ' (x j) * P x j| ≤
      2 * K * C * ∫ x in O, E x := by
  let f : Point n → ℝ := fun x => 2 * χ (x j) * χ' (x j) * P x j
  have eq : (∫ x in Icc a b, f x) = ∫ x in O, f x := by
    rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator hO]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    by_cases h : x ∈ O
    · exact (indicator_of_mem h f).symm
    · have hz : χ' (x j) = 0 := Classical.byContradiction fun hne => h (hsupp x hx hne)
      simp [f, hz, indicator_of_not_mem h]
  change |∫ x in Icc a b, f x| ≤ _
  rw [eq, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply setIntegral_mono_on (Integrable.abs hi) (Integrable.const_mul hiE _) hO
  intro x hx
  have he := hE x hx
  by_cases hz : χ' (x j) = 0
  · simp only [f, hz, mul_zero, zero_mul, abs_zero]
    positivity
  dsimp [f]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : 2 * |χ (x j)| ≤ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hχ x hx) (by norm_num : (0:ℝ) ≤ 2)
  have hc := mul_le_mul hl (hχ' x hx) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_assoc (2 * K) C (E x)]
  exact mul_le_mul hc (hP x hx hz) (abs_nonneg _) (by positivity)


/-- The same collar constant works for the weighted sum over all orders.
The weights enter squared, and only the upper bound ρ² ≤ 1 is used. -/
theorem weighted_collar_estimate {ι : Type*} (s : Finset ι)
    {ρ : ι → ℝ} {F : ι → Point n → Point n} {E : ι → Point n → ℝ}
    {O : Set (Point n)} {K C : ℝ}
    (hO : MeasurableSet O) (hsub : O ⊆ Icc a b)
    (hsupp : ∀ x ∈ Icc a b, χ' (x j) ≠ 0 → x ∈ O)
    (hχ : ∀ x ∈ O, |χ (x j)| ≤ 1) (hχ' : ∀ x ∈ O, |χ' (x j)| ≤ K)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hρ : ∀ i ∈ s, ρ i ^ 2 ≤ 1)
    (hE : ∀ i ∈ s, ∀ x ∈ O, 0 ≤ E i x)
    (hP : ∀ i ∈ s, ∀ x ∈ O, χ' (x j) ≠ 0 → |F i x j| ≤ C * E i x)
    (hi : ∀ i ∈ s, IntegrableOn (fun x => 2 * χ (x j) * χ' (x j) * F i x j) O)
    (hiE : ∀ i ∈ s, IntegrableOn (E i) O) :
    (∑ i ∈ s, ρ i ^ 2 * |∫ x in Icc a b, 2 * χ (x j) * χ' (x j) * F i x j|) ≤
      2 * K * C * ∑ i ∈ s, ∫ x in O, E i x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i h
  exact (mul_le_of_le_one_left (abs_nonneg _) (hρ i h)).trans
    (collar_estimate hO hsub hsupp hχ hχ' hK hC (hE i h) (hP i h) (hi i h) (hiE i h))

end Cell
end Cusp.Strip
