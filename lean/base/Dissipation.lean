import Uniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Keeping the two favourable terms in the energy identity

Only the regular interval is used. The minimum need not have a two-sided
derivative. We add the primitive of the continuous lower bound for the
dissipation to the energy before applying the right-derivative comparison.
-/
namespace Cusp.Dissipation
open Set MeasureTheory Spatial Spatial.Density Orders Absorption Balances Integrated
noncomputable section

variable {a b : ℝ}

/-- An estimate for the energy and the accumulated dissipation with a single constant. -/
theorem accumulate {μ E W : ℝ → ℝ} {c K C ε : ℝ}
    (w : Time.Clock μ a b c) (hk : 0 ≤ K)
    (hE : ContinuousOn E (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ E t)
    (cw : ContinuousOn W (Icc a b)) (pw : ∀ t ∈ Icc a b, 0 ≤ W t)
    (hstart : E a ≤ C * ε^2)
    (hd : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt E d (Ici t) t ∧
      d + W t ≤ K * μ t ^ (-(9 : ℝ) / 10) * (E t + ε^2)) :
    E b + (∫ s in a..b, W s) + ε^2 ≤ Real.exp (10*K/c) * (C+1) * ε^2 := by
  -- Extend only W, to use two-sided differentiation for its primitive.
  let V := fun t : ℝ => W (max a (min t b))
  have cv : Continuous V := cw.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _, max_le w.ordered (min_le_right _ _)⟩)
  have eq (t : ℝ) (ht : t ∈ Icc a b) : V t = W t := by
    unfold V
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let I := fun t => ∫ s in a..t, V s
  have dI (t : ℝ) : HasDerivAt I (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable a t)
      (cv.stronglyMeasurableAtFilter _ _) cv.continuousAt
  have pi (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ I t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => by
      have hi : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      rw [eq s hi]
      exact pw s hi)
  have hb : (∫ s in a..b, W s) = I b := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le w.ordered]
    exact fun s hs => (eq s hs).symm
  rw [hb]
  refine Time.uniform (E := fun t => E t + I t) w hk
    (hE.add (show Continuous I from continuous_iff_continuousAt.mpr
      fun t => (dI t).continuousAt).continuousOn)
    (fun t ht => add_nonneg (hpos t ht) (pi t ht)) ?_ ?_
  · simpa only [I, intervalIntegral.integral_same, add_zero] using hstart
  · intro t ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨d,de,h⟩ := hd t ht
    refine ⟨_,de.add (dI t).hasDerivWithinAt,?_⟩
    rw [eq t hi]
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (pi t hi)) le_rfl)
      (mul_nonneg hk (Real.rpow_nonneg (w.pos t hi).le _)))

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {ι κ : Type*}
  {m : Measure Z} [IsFiniteMeasure m]

/-- P is the sum of the two spatial integrals in the lower multiplier estimate.
Its continuous value at the final endpoint is sufficient. No integrated
dissipation or estimate on a derivative of P is assumed. -/
theorem spacetime
    (S : Finset ι) (T : Finset κ) (p : ι → ℝ) (γ : κ → ℝ)
    (f : ι → Density Z a b) (g : κ → Density Z a b)
    (F μ : ℝ → ℝ) (J D : ℝ → Z → ℝ)
    {d : ℕ} {N L c c₀ cM D₀ M radius A₀ G ζ ν δ ε A B K C : ℝ}
    (param : Closure.Admissible c₀ cM D₀ M radius (cost A₀ G ζ) ζ ν δ)
    (hc₀ : 0 < c₀) (hab : a ≤ b) (hc : 0 < c) (hL : 0 ≤ L)
    (slab : Spacing.Slab J D μ a b)
    (hinit : μ a ≤ 1) (hpos : ∀ t ∈ Icc a b, ∀ z, 0 < J t z)
    (hfall : ∀ t ∈ Ico a b, ∀ z, D t z ≤ -c)
    (hratio : ∀ t ∈ Ico a b, ∀ z, -D t z ≤ (1+1/20)*c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hG : 0 < G)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ N) (hγ : ∀ i ∈ T, 0 ≤ γ i)
    (hN : 6/5 * Weights.s₀ d + L/(2*c) + 1 < 3/20 * N)
    (hf : ∀ t ∈ Icc a b, ∀ i ∈ S, ∀ z, 0 ≤ (f i).val t z)
    (hg : ∀ t ∈ Icc a b, ∀ i ∈ T, ∀ z, 0 ≤ (g i).val t z)
    (hstart : energy m S (fun i => Bootstrap.exponent d N (p i)) μ f a +
        energy m T γ μ g a ≤ C * ε^2)
    (cover : ∀ t ∈ Icc a b,
      Comparison m S T (fun i => Bootstrap.exponent d N (p i)) γ f g t (μ t) K (F t) ε)
    (H : ∀ t ∈ Ico a b, Upper m S (fun i => Bootstrap.exponent d N (p i)) p f
         (J t) (D t) t (μ t) L (A*((μ t) ^ (-(4:ℝ)/5)*F t ^ 2 + ε^2)))
    (Lw : ∀ t ∈ Ico a b, Lower m T γ g t (μ t) c₀ cM A₀ G ν δ D₀
         ((μ t) ^ (-(3:ℝ)/5)*F t ^ 2) (B*((μ t) ^ (-(9:ℝ)/10)*F t ^ 2 + ε^2)))
    (P : ℝ → ℝ) (cp : ContinuousOn P (Icc a b)) (pp : ∀ t ∈ Icc a b, 0 ≤ P t)
    (ep : ∀ t, ∀ ht : t ∈ Ico a b, P t =
      (∫ z, (Lw t ht).x z ^ 2 ∂m) + (∫ z, (Lw t ht).y z ^ 2 ∂m)) :
    energy m S (fun i => Bootstrap.exponent d N (p i)) μ f b + energy m T γ μ g b +
      (∫ t in a..b, 2 * (c / μ t) * energy m S (fun i => Bootstrap.exponent d N (p i)) μ f t +
        min (c₀/2) 1 * P t) + ε^2 ≤
    Real.exp (10 * ((A+(B+ζ))*(K+1)) / c) * (C+1) * ε^2 := by
  let β (i : ι) := Bootstrap.exponent d N (p i)
  let U := energy m S β μ f
  let E := fun t => U t + energy m T γ μ g t
  let W := fun t => 2 * (c / μ t) * U t + min (c₀/2) 1 * P t
  have w := Spacing.clock slab hab hc hinit hpos hfall
  have hζ := param.zeta_pos
  have hU : ContinuousOn U (Icc a b) := energy_cont m S β μ f w.cont w.pos
  have pU (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ U t := energy_pos m S β μ f (w.pos t ht) (hf t ht)
  have pE (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ E t :=
    add_nonneg (pU t ht) (energy_pos m T γ μ g (w.pos t ht) (hg t ht))
  have cW : ContinuousOn W (Icc a b) :=
    ((continuousOn_const.mul (continuousOn_const.div w.cont (fun t ht =>
      (w.pos t ht).ne'))).mul hU).add (continuousOn_const.mul cp)
  have pW (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ W t :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hc.le (w.pos t ht).le)) (pU t ht))
      (mul_nonneg (le_min (by positivity) zero_le_one) (pp t ht))
  have hB' := add_nonneg hB hζ.le
  refine accumulate (E := E) (W := W) w
    (mul_nonneg (add_nonneg hA hB') (add_nonneg hK zero_le_one))
    (hU.add (energy_cont m T γ μ g w.cont w.pos)) pE cW pW hstart ?_
  intro t ht
  have hi := Ico_subset_Icc_self ht
  have hm := w.pos t hi
  have h1 := Hierarchy.clock_le_one w hi
  obtain ⟨q,dq,hq⟩ := w.falls t ht
  have hr : c ≤ -q := by linarith only [hq]
  have hu := upper (H t ht) hm (fun z => (slab.least t hi).2 ⟨z,rfl⟩)
    hc hr (hratio t ht) (fun i hi => (hp i hi).1) hL
  have pm (i : ι) (hi' : i ∈ S) : 0 ≤ mass m (f i) t := integral_nonneg (hf t hi i hi')
  obtain ⟨u',du,hu'⟩ := Differentiation.top_estimate S β p (fun i => mass m (f i))
    (fun i => change m (f i) t) hm dq (fun i _ => mass_right m (f i) ht) pm hc hL hr hu
  obtain ⟨l',dl,hl⟩ := low_derivative m T γ μ g ht hm dq
    (hq.trans (neg_nonpos.mpr hc.le)) hγ (hg t hi)
  have hs := hl.trans (lower (Lw t ht) hc₀ hζ hG)
  have hl' := hs.trans (add_le_add le_rfl (normalize hm h1 hζ))
  have hq' := div_nonneg (hc.le.trans hr) hm.le
  have joint := Closure.closed_estimate S
    (fun i => μ t ^ (2 * β i) * mass m (f i) t) β p
    param (fun i hi => mul_nonneg (Real.rpow_nonneg hm.le _) (pm i hi))
    (fun i hi => (hp i hi).2) (fun i _ => Weights.b_ge_raw _ _ _) hN hq'
    hm h1 (pE t hi) hA hB' (Integrated.compare hK (cover t hi)) hu' hl'
  have ix : 0 ≤ ∫ z, (Lw t ht).x z ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have iy : 0 ≤ ∫ z, (Lw t ht).y z ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  rw [Real.sq_sqrt ix, Real.sq_sqrt iy, ← ep t ht] at joint
  refine ⟨u'+l',du.add dl, le_trans ?_ joint⟩
  unfold W
  rw [← add_assoc (u'+l')]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hm.le) (by norm_num))
    (pU t hi))) le_rfl

end
end Cusp.Dissipation
