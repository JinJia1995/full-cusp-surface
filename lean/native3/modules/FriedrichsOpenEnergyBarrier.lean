import FriedrichsEnergyBarrier

namespace Cusp.LocalConstruction
open Set

/-- Two-sided application of the scalar barrier on an available open
trajectory window, with the smallness condition depending only on the
actual elapsed time. -/
theorem energy_lt_barrier_on_symmetric_prefix
    (E : ℝ → ℝ) {a B D : ℝ} (hD : 0 ≤ D)
    (hder : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ E x)
    (hsl : ∀ x ∈ Ioo (-a) a, E x < B → |deriv E x| ≤ D)
    (t : ℝ) (ht : t ∈ Ioo (-a) a) (hsmall : E 0 + D*|t| < B) :
    E t < B := by
  have ha : 0 < a := by linarith [ht.1, ht.2]
  obtain ht₀ | ht₀ := le_total 0 t
  · have hseg : Icc 0 t ⊆ Ioo (-a) a := fun x hx =>
      ⟨by linarith [hx.1], hx.2.trans_lt ht.2⟩
    have hsmall' : E 0 + D*(t-0) < B := by simpa [abs_of_nonneg ht₀] using hsmall
    exact energy_lt_barrier_of_hasDerivAt E (deriv E) ht₀ hD
      (fun x hx => (hder x (hseg hx)).hasDerivAt)
      (fun x hx h => by simpa only [Real.norm_eq_abs] using hsl x (hseg hx) h)
      hsmall' t ⟨ht₀,le_rfl⟩
  · let E₀ := fun x : ℝ => E (-x)
    have hneg : 0 ≤ -t := neg_nonneg.mpr ht₀
    have hseg (x : ℝ) (hx : x ∈ Icc 0 (-t)) : -x ∈ Ioo (-a) a :=
      ⟨by linarith [hx.2, ht.1], by linarith [hx.1]⟩
    have hd (x : ℝ) (hx : x ∈ Icc 0 (-t)) : HasDerivAt E₀ (-deriv E (-x)) x := by
      simpa [E₀] using ((hder (-x) (hseg x hx)).hasDerivAt.comp x (hasDerivAt_id x).neg)
    have hB (x : ℝ) (hx : x ∈ Icc 0 (-t)) (h : E₀ x < B) : ‖-deriv E (-x)‖ ≤ D := by
      simpa only [norm_neg, Real.norm_eq_abs] using hsl (-x) (hseg x hx) h
    have hsmall' : E₀ 0 + D*((-t)-0) < B := by simpa [E₀, abs_of_nonpos ht₀] using hsmall
    have h := energy_lt_barrier_of_hasDerivAt E₀ (fun x => -deriv E (-x))
      hneg hD hd hB hsmall' (-t) ⟨hneg,le_rfl⟩
    simpa [E₀] using h

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.energy_lt_barrier_on_symmetric_prefix
