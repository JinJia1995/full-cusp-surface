import MHDFourCusp.TimeReserve

/-!
# A spacing estimate in terms of the time remaining

For the regular perturbation estimate a lower bound proportional
to ε alone loses a power over an interval of length 1/ε. Use the
coarse expansion to retain the time remaining. Only the final
unit interval near the minimizing label needs the sharper quadratic
lower bound at the actual contact time.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open MHD MHD.Linearized PlaneRays PlaneFlow Regional Set Filter Topology
open scoped ContDiff

variable {D r ε s T a J : ℝ} {d : Localization.Profile}

theorem time_weight {K u L : ℝ} {S : Set ℝ} (c : d.Control S u K)
    (hD : 0 ≤ D) (hL : 0 < L) (hr : 0 < r) :
    ∃ A > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s a J T : ℝ,
      a ∈ S → 0 ≤ s → ε*s ≤ L → s < T → T < d.time ε + 1 →
      d.Spacing D ε s a J →
      (d.time ε - 1 < s → a ∈ Icc (d.a₀-r) (d.a₀+r) → d.k/2 * (ε*(T-s)) ≤ J) →
      ε*(T-s) ≤ A*J := by
  let m := min 1 (d.k*1/2)
  let P := Localization.Profile.coarseCost K D L + d.k * (|d.σ|+1)
  have hk := d.k_pos
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hP : 0 ≤ P := by
    have := c.bound
    unfold P Localization.Profile.coarseCost
    positivity
  let A := (1+P/m)/d.k
  have ha : 0 < A := by unfold A; positivity
  have ho : ∀ᶠ ε in 𝓝 (0:ℝ), ε+ε*d.k+d.lowerCost u K D 1*ε^2 < u/2*r^2 := by
    apply (show Continuous (fun ε : ℝ => ε+ε*d.k+d.lowerCost u K D 1*ε^2) by
      fun_prop).continuousAt.eventually_lt continuousAt_const
    simpa using mul_pos (half_pos c.positive) (sq_pos_of_ne_zero hr.ne')
  refine ⟨max A (2/d.k),ha.trans_le (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,c.before hD zero_lt_one L,
    eventually_nhdsWithin_of_eventually_nhds ho,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε early small hsmall s a J T hS hs ht hT h₁ hJ near
  have he : 0 < ε := hε
  have hj (hj : m*ε ≤ J) : ε*(T-s) ≤ max A (2/d.k) * J := by
    have pos := (mul_pos hm he).le.trans hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) pos)
    rw [show A = _ from rfl,div_mul_eq_mul_div,le_div_iff₀ hk]
    have hc := c.coarse hS hD he (le_of_lt hsmall) hs ht hJ
    have h₀ := d.scaled_time he (rfl : T-d.time ε = T-d.time ε)
    have he' := mul_le_mul_of_nonneg_left
      (show d.σ + (T - d.time ε) ≤ |d.σ|+1 by linarith only [le_abs_self d.σ,h₁])
      (mul_pos he hk).le
    have hcost : P*ε ≤ P/m*J := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hm]
      linarith only [mul_le_mul_of_nonneg_left hj hP]
    unfold P at hcost
    linarith only [hc,hcost,he',congrArg (· * d.k) h₀,d.normalized]
  by_cases h : d.time ε - 1 < s
  · by_cases hb : a ∈ Icc (d.a₀-r) (d.a₀+r)
    · have hl := near h hb
      have pos := (mul_pos (half_pos hk) (mul_pos he (sub_pos.mpr hT))).le.trans hl
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)
      rw [div_mul_eq_mul_div,le_div_iff₀ hk]
      linarith only [hl]
    · apply hj
      have hd : r ≤ |a-d.a₀| := by
        by_contra! hh
        rw [abs_lt] at hh
        exact hb ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
      have hv : |s-d.time ε| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [h],by linarith only [hT,h₁]⟩
      have he' := c.lower hS he rfl hv hJ
      have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 2) (half_pos c.positive).le
      have hp := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (mul_pos he hk).le
      have hm' : m*ε ≤ ε := mul_le_of_le_one_left he.le (min_le_left _ _)
      linarith only [hm',hl,hp,he',small]
  · exact hj (early _ _ _ hS hs ht (le_of_not_gt h) hJ)



variable {T₀ : ℝ → ℝ} {U : PlaneRays.Profile} {C τ b x : Family → ℝ}
  {i : Family} {z : Point}

theorem last_interval (g : Ready ε 1 D r C T₀ U τ b x)
    (hs : s < τ i) (ht : (timingData i).time ε - 1 < s)
    (ha : a ∈ Icc (firstLabel i-r) (firstLabel i+r)) :
    (timingData i).k/2 * (ε*(τ i-s)) ≤ Interaction.spacing (X U i) (s,a) := by
  obtain ⟨J,Y,v,G,A,b',u,w,hp,_,reg,hc,_⟩ := g.formation.formation i
  have hv := (hc.temporal reg ⟨ht.le,hs.le⟩ ha).1
  have h₀ := (hc.spatial reg ha).1
  have hn := (mul_nonneg (div_pos (timingData i).curvature_pos (by norm_num : (0:ℝ) < 4)).le
    (sq_nonneg _)).trans h₀
  rw [hp.spacing s hs] at hv
  change ε*(timingData i).k/2*(τ i-s) ≤ Interaction.spacing (X U i) (s,a) - J (τ i) a at hv
  linarith only [hv,hn]

def Weighted (ε A : ℝ) (i : Family) (T₀ : ℝ → ℝ) (U : PlaneRays.Profile) (t : ℝ) :=
  ∀ z, Below T₀ z → 73 ≤ z.1 → |α U i z| ≤ 18 →
    ε*(t-z.1) ≤ A*Bootstrap.J (X U) (α U) i z

theorem weighted (hr : 0 < r) :
    ∃ A : Family → ℝ, (∀ i, 0 < A i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T₀ U τ b x}, Ready ε 1 D r C T₀ U τ b x →
        ∀ i, Weighted ε (A i) i T₀ U (τ i) := by
  obtain ⟨B,hB,hacc⟩ := accuracy
  have hh (i : Family) : (timingData i).a₀ ∈ Icc (-18:ℝ) 18 :=
    abs_le.mp ((first_label_bound i).trans (by norm_num))
  choose u K c using fun i => (timingData i).control isCompact_Icc (convex_Icc _ _) (hh i)
  choose A hA ha using fun i => time_weight (c i) hB.le horizon_pos hr
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_all.mpr ha,hacc] with ε he acc D C T₀ U τ b x g i z hz ht hi
  have hcap := fun v => (g.tops.horizon_bound v).le
  have hε := g.formation.endpoints.separation.positive
  have ht' := g.tops.before z hz i hi
  have hl := (le_div_iff₀' hε).mp (hz.2.le.trans (hcap _))
  have hJ := (acc T₀ U g.formation.regular hcap z hz ht i hi z.1 ⟨ht,le_rfl⟩).expansion.J
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (g.formation.hit i).trace
  exact he i z.1 (α U i z) _ (τ i) (abs_le.mp hi) hz.1 hl ht' hit.early hJ
    (fun hs ha => last_interval g ht' hs ha)

end MHDFourCusp.RegularCost
end
