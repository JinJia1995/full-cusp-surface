import MHDFourCusp.FirstSmall
import MHDFourCusp.FirstReference

/-!
# Uniform spacing on the horizontal slice away from the first cusp

The delay separates the other three families. A small spacing in
the remaining family would locate the physical point within O(ε⁷)
of its plane contact. Only a fixed multiple of ε⁶ is excluded.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD MHD.PlaneEquations PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

variable {r W : ℝ}

theorem gap_away (hr : 0 < r) (hW : 0 < W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
      ∀ z : PlaneFlow.Point, z.1 = τ rightFast-ε^50 →
        W*ε^6 ≤ |z.2-x rightFast| → Enough V (1*ε^14) z := by
  obtain ⟨A,ha,hw⟩ := weighted hr
  have delay (i) : ∀ᶠ e in 𝓝 (0:ℝ), A i*e^14 < PlaneEndpoint.gap := by
    apply (show ContinuousAt (fun e : ℝ => A i*e^14) 0 by fun_prop).eventually_lt continuousAt_const
    simpa using PlaneEndpoint.gap_pos
  let K := 5*upper rightFast*(Real.sqrt (lower rightFast))⁻¹
  have cost : ∀ᶠ e in 𝓝 (0:ℝ), K*e+2*e^44 < W := by
    apply (show ContinuousAt (fun e : ℝ => K*e+2*e^44) 0 by fun_prop).eventually_lt continuousAt_const
    simpa using hW
  filter_upwards [hw,(eventually_all.mpr delay).filter_mono nhdsWithin_le_nhds,
    cost.filter_mono nhdsWithin_le_nhds,small_in_band hr rightFast,Ioo_mem_nhdsGT zero_lt_one]
    with ε w hdel hcost hsmall he D C T U τ a x g V v z time away ht i hi
  have sep := g.formation.endpoints.separation
  have hε := sep.positive
  have ht' : z.1 < τ rightFast := time.trans_lt (sub_lt_self _ (pow_pos hε 50))
  have hz : Below (fun _ => τ rightFast) z := ⟨le_trans (by norm_num) ht,ht'⟩
  obtain ⟨_,_,c⟩ := g.control
  have bg := (c.estimate _ _ v (fun _ => (cap g).le)).bg
  rw [one_mul]
  by_contra! tiny
  by_cases h : i = rightFast
  · subst i
    obtain ⟨inside,inv,same,eq⟩ := matching g v bg hz hi
    obtain ⟨late,band⟩ := hsmall g _ inside ht (by rw [inv]; exact hi) (eq.trans_lt tiny)
    rw [inv] at band
    have hJ := eq.trans_lt tiny
    unfold Bootstrap.J Bootstrap.q at hJ
    rw [inv] at hJ
    have gap : τ rightFast-z.1 ≤ 1 := by
      rw [time,sub_sub_cancel]
      exact pow_le_one₀ hε.le he.2.le
    have pos := tiny_on_band g he.2.le (s := z.1) (i := rightFast)
      ⟨late.le,ht'⟩ gap band hJ
    change X U rightFast (z.1,α V rightFast z) = z.2 at same
    rw [same,show τ rightFast-z.1 = ε^50 by rw [time,sub_sub_cancel]] at pos
    apply (not_le_of_gt (mul_lt_mul_of_pos_right hcost (pow_pos hε 6)))
    exact (away.trans pos).trans_eq (by dsimp [K]; ring)
  · have edge := sep.delay i rightFast (by cases i <;> first | decide | contradiction)
    have l := (div_lt_iff₀' hε).mp edge
    have bound := transfer g v bg (w g) i z hz ht hi
    exact not_lt_of_ge (show A i*ε^14 ≤ ε*(τ i-z.1) from
      (hdel i).le.trans (l.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht'.le _) hε.le)))
      (bound.trans_lt (mul_lt_mul_of_pos_left tiny (ha i)))

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.gap_away
