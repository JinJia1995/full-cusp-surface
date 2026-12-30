import MHDFourCusp.FirstQuadratic

/-!
# Small spacing forces the center of the last plane strip

There are three independent issues: exclusion outside the minimizing
label band, control of the inverse label in that band, and control of
the physical position of that very label.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9200
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD MHD.Linearized PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

variable {D r ε s b : ℝ} {U : PlaneRays.Profile}
    {T : ℝ → ℝ} {C τ a x : Family → ℝ} {i : Family}

def lower (i : Family) := min ((timingData i).k/2) ((timingData i).curvature/4)
def upper (i : Family) := max (3*(timingData i).k/2) (3*(timingData i).curvature/4)

theorem lower_pos (i : Family) : 0 < lower i :=
  lt_min (half_pos (timingData i).k_pos) (div_pos (timingData i).curvature_pos (by norm_num))

theorem upper_pos (i : Family) : 0 < upper i :=
  (half_pos (mul_pos (by norm_num : (0:ℝ)<3) (timingData i).k_pos)).trans_le (le_max_left _ _)

theorem position_on_band (g : Ready ε 1 D r C T U τ a x) (he : ε ≤ 1)
    (hs : s ∈ Ico ((timingData i).time ε-1) (τ i)) (gap : τ i-s ≤ 1)
    (hb : b ∈ Icc (firstLabel i-r) (firstLabel i+r)) :
    |X U i (s,b)-X U i (s,a i)| ≤ 5*upper i*|b-a i| := by
  let S := Icc (firstLabel i-r) (firstLabel i+r)
  let f := fun l => X U i (s,l)
  have hε := g.formation.endpoints.separation.positive
  have ha : a i ∈ S := Ioo_subset_Icc_self (anchor_inside g i)
  have h₀ : 0 ≤ s := le_trans (by norm_num : (0:ℝ) ≤ 73) ((g.formation.late i).trans hs.1)
  have der (l : ℝ) (hl : l ∈ S) :
      HasDerivAt f (Interaction.spacing (X U i) (s,l)) l := by
    have att := g.formation.attained i s l ⟨h₀,hs.2⟩ (band_admissible g hl)
    have chain := (att.travel.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_const l s).prodMk (hasDerivAt_id' l))
    exact chain
  have bound (l : ℝ) (hl : l ∈ S) : ‖deriv f l‖ ≤ 5*upper i := by
    have near : |l-a i| ≤ 2 := abs_le.mpr
      ⟨by linarith only [hl.1,ha.2,g.small],by linarith only [hl.2,ha.1,g.small]⟩
    have sq : (l-a i)^2 ≤ 4 := by
      simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) near 2
    obtain ⟨low,high⟩ := quadratic_at g hs hl
    have pos : 0 ≤ Interaction.spacing (X U i) (s,l) :=
      (mul_nonneg (lower_pos i).le
        (add_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hs.2.le)) (sq_nonneg _))).trans low
    rw [(der l hl).deriv,Real.norm_eq_abs,abs_of_nonneg pos,mul_comm (5:ℝ)]
    exact high.trans (mul_le_mul_of_nonneg_left
      (by linarith only [sq,mul_le_of_le_one_left (sub_nonneg.mpr hs.2.le) he,gap]) (upper_pos i).le)
  have h := (convex_Icc (𝕜 := ℝ) (firstLabel i-r) (firstLabel i+r)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (der z hz).differentiableAt) bound ha hb
  simpa only [Real.norm_eq_abs] using h

theorem tiny_on_band (g : Ready ε 1 D r C T U τ a x) (he : ε ≤ 1)
    (hs : s ∈ Ico ((timingData i).time ε-1) (τ i)) (gap : τ i-s ≤ 1)
    (hb : b ∈ Icc (firstLabel i-r) (firstLabel i+r))
    (tiny : Interaction.spacing (X U i) (s,b) < ε^14) :
    |X U i (s,b)-x i| ≤ 5*upper i*((Real.sqrt (lower i))⁻¹*ε^7)+2*(τ i-s) := by
  have hε := g.formation.endpoints.separation.positive
  have plus := Real.sqrt_pos.mpr (lower_pos i)
  have q := ((quadratic_at g hs hb).1).trans_lt tiny
  have sq : (Real.sqrt (lower i)*|b-a i|)^2 ≤ (ε^7)^2 := by
    rw [mul_pow,Real.sq_sqrt (lower_pos i).le,sq_abs,← pow_mul]
    exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hε.le (sub_nonneg.mpr hs.2.le))) (lower_pos i).le).trans q.le
  have lab : |b-a i| ≤ (Real.sqrt (lower i))⁻¹*ε^7 :=
    (le_inv_mul_iff₀ plus).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp sq)
  have h₀ : 0 ≤ s := le_trans (by norm_num : (0:ℝ) ≤ 73) ((g.formation.late i).trans hs.1)
  exact (abs_sub_le _ (X U i (s,a i)) _).trans
    (add_le_add ((position_on_band g he hs gap hb).trans
      (mul_le_mul_of_nonneg_left lab (mul_pos (by norm_num) (upper_pos i)).le))
      (along_anchor g ⟨h₀,hs.2⟩))

theorem small_in_band (hr : 0 < r) (i : Family) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ z, Below T z → 73 ≤ z.1 → |α U i z| ≤ 18 →
      Bootstrap.J (X U) (α U) i z < ε^14 →
        (timingData i).time ε-1 < z.1 ∧
        α U i z ∈ Icc (firstLabel i-r) (firstLabel i+r) := by
  obtain ⟨P,hP,acc⟩ := accuracy
  let d := timingData i
  have center : d.a₀ ∈ Icc (-18:ℝ) 18 := abs_le.mp ((first_label_bound i).trans (by norm_num))
  obtain ⟨u,K,c⟩ := d.control isCompact_Icc (convex_Icc _ _) center
  have eps : ∀ᶠ e in 𝓝 (0:ℝ), e^13 < min 1 (d.k*1/2) :=
    (show ContinuousAt (fun e : ℝ => e^13) 0 by fun_prop).eventually_lt continuousAt_const
      (by have := d.k_pos; simp; positivity)
  have ho : ∀ᶠ e in 𝓝 (0:ℝ), e^14+e*d.k+d.lowerCost u K P 1*e^2 < u/2*r^2 := by
    apply (show ContinuousAt (fun e : ℝ => e^14+e*d.k+d.lowerCost u K P 1*e^2) 0 by
      fun_prop).eventually_lt continuousAt_const
    simpa using mul_pos (half_pos c.positive) (sq_pos_of_ne_zero hr.ne')
  filter_upwards [acc,c.before hP.le zero_lt_one horizon,eps.filter_mono nhdsWithin_le_nhds,
    ho.filter_mono nhdsWithin_le_nhds] with ε accurate early small low D C T U τ a x g z hz ht hi tiny
  have he := g.formation.endpoints.separation.positive
  have hcap := fun y => (g.tops.horizon_bound y).le
  have limit := (le_div_iff₀' he).mp (hz.2.le.trans (hcap _))
  have hJ := (accurate T U g.formation.regular hcap z hz ht i hi z.1 ⟨ht,le_rfl⟩).expansion.J
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (g.formation.hit i).trace
  have bound : d.time ε-1 < z.1 := by
    by_contra! h
    have h₀ := early _ _ _ (abs_le.mp hi) hz.1 limit h hJ
    have fee := mul_lt_mul_of_pos_right small he
    rw [← pow_succ] at fee
    exact not_le_of_gt (tiny.trans fee) h₀
  refine ⟨bound,?_⟩
  have hv : |z.1-d.time ε| ≤ 1 := by
    have hi' : z.1 < d.time ε+1 := (g.tops.before z hz i hi).trans hit.early
    exact abs_le.mpr ⟨by linarith only [bound],by linarith only [hi']⟩
  by_contra miss
  have hd : r ≤ |α U i z-d.a₀| := by
    by_contra hmiss
    have h := abs_lt.mp (lt_of_not_ge hmiss)
    change α U i z ∉ Icc (d.a₀-r) (d.a₀+r) at miss
    exact miss ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have lowerJ := c.lower (abs_le.mp hi) he rfl hv hJ
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 2) (half_pos c.positive).le
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (mul_pos he d.k_pos).le
  dsimp only [d] at low lowerJ hl hp
  change Interaction.spacing (X U i) (z.1, α U i z) < ε^14 at tiny
  linarith only [hl,hp,lowerJ,low,tiny]

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.tiny_on_band
#print axioms MHDFourCusp.RegularCost.Horizontal.small_in_band
