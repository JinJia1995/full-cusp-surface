import MHDFourCusp.PhysicalTube

/-!
# Rate of the minimum without differentiating a minimizing label

At a fixed label compare the spacing at the two times. At a fixed
time compare the values at the two labels. These two inequalities
squeeze the rate of the minimum between two vertical secants.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Tube
open MHD MHD.PlaneEquations MHD.Pressure Set Filter Topology
open scoped ContDiff

variable {l t R ρ s y : ℝ} {J : Scalar} {m : ℝ → ℝ}

def rate (J : Scalar) (l t R : ℝ) : Scalar :=
  fun q => fderivWithin ℝ J (outgoing (Ioc l t) R) q (1,0)

theorem rate_continuous (h : ContDiffOn ℝ ∞ J (outgoing (Ioc l t) R)) :
    ContinuousOn (rate J l t R) (outgoing (Ioc l t) R) :=
  ((h.fderivWithin ((uniqueDiffOn_Ioc _ _).prod isOpen_Ioo.uniqueDiffOn)
    (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn

theorem vertical (h : ContDiffOn ℝ ∞ J (outgoing (Ioc l t) R))
    (hs : s ∈ Ioc l t) (hy : |y| < R/4) :
    HasDerivWithinAt (fun u => J (u,y)) (rate J l t R (s,y)) (Ioc l t) s := by
  have hh := (h.differentiableOn (by simp) (s,y) ⟨hs,abs_lt.mp hy⟩).hasFDerivWithinAt
  have hd : HasDerivAt (fun u => (u,y)) (1,0) s := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hm : MapsTo (fun u => (u,y)) (Ioc l t) (outgoing (Ioc l t) R) :=
    fun _ hu => ⟨hu,abs_lt.mp hy⟩
  exact hh.comp_hasDerivWithinAt s hd.hasDerivWithinAt hm

theorem secant (h : ContDiffOn ℝ ∞ J (outgoing (Ioc l t) R))
    (hs : s ∈ Ioo l t) (hy : |y| < R/4) :
    ∃ u ∈ Ioo s t, rate J l t R (u,y) = (J (t,y)-J (s,y))/(t-s) := by
  have hh (u) (hu : u ∈ Icc s t) := vertical h (show u ∈ Ioc l t from
    ⟨hs.1.trans_le hu.1,hu.2⟩) hy
  refine exists_hasDerivAt_eq_slope (fun u => J (u,y)) (fun u => rate J l t R (u,y)) hs.2
    (fun u hu => (hh u hu).continuousWithinAt.mono (fun _ hz => ⟨hs.1.trans_le hz.1,hz.2⟩)) ?_
  intro u hu
  exact (hh u (Ioo_subset_Icc_self hu)).hasDerivAt (mem_of_superset
    (Ioo_mem_nhds (hs.1.trans hu.1) hu.2) Ioo_subset_Ioc_self)

theorem secant_limit (h : ContDiffOn ℝ ∞ J (outgoing (Ioc l t) R)) (hl : l < t)
    (hR : 0 < R) (hm : Tendsto m (𝓝[<] t) (𝓝 0)) :
    Tendsto (fun s => (J (t,m s)-J (s,m s))/(t-s)) (𝓝[<] t) (𝓝 (rate J l t R (t,0))) := by
  have hr : |(0:ℝ)| < R/4 := by rw [abs_zero]; positivity
  have hv := rate_continuous h (t,0) ⟨right_mem_Ioc.mpr hl,abs_lt.mp hr⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨w,hw,hb⟩ := Metric.continuousWithinAt_iff.mp hv δ hδ
  have ht : Tendsto (fun s => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT hl,Metric.tendsto_nhds.mp hm w hw,
    Metric.tendsto_nhds.mp ht w hw,hm.abs.eventually (gt_mem_nhds hr)] with s hs h₁ h₂ h₃
  obtain ⟨u,hu,he⟩ := secant h hs h₃
  rw [←he]
  apply hb (x := (u,m s)) ⟨⟨hs.1.trans hu.1,hu.2.le⟩,abs_lt.mp h₃⟩
  rw [Prod.dist_eq]
  refine max_lt ?_ h₁
  change dist u t < w
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2.le)]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2.le)] at h₂
  linarith only [h₂,hu.1]

theorem minimum_rate (h : ContDiffOn ℝ ∞ J (outgoing (Ioc l t) R)) (hl : l < t)
    (hρ : 0 < ρ) (hR : ρ < R/4) (hz : J (t,0) = 0)
    (hn : ∀ y ∈ Labels ρ, 0 ≤ J (t,y))
    (hm : ∀ᶠ s in 𝓝[<] t, Minimizes (fiber J s) ρ (m s))
    (hc : Tendsto m (𝓝[<] t) (𝓝 0)) :
    Tendsto (fun s => J (s,m s)/(t-s)) (𝓝[<] t) (𝓝 (-rate J l t R (t,0))) := by
  have hp : 0 < R := by linarith
  have h₁ := (secant_limit h hl hp hc).neg
  have h₂ := (secant_limit h hl hp (m := fun _ => 0) tendsto_const_nhds).neg
  have h₀ : (0:ℝ) ∈ Labels ρ := ⟨neg_nonpos.mpr hρ.le,hρ.le⟩
  refine h₁.squeeze' h₂ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hm] with s hs hmin
    rw [← neg_div,neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ (hn _ hmin.1)) (sub_nonneg.mpr (le_of_lt hs))
  · filter_upwards [self_mem_nhdsWithin,hm] with s hs hmin
    rw [hz,zero_sub,neg_div,neg_neg]
    exact div_le_div_of_nonneg_right (hmin.2 0 h₀) (sub_nonneg.mpr (le_of_lt hs))

end MHDFourCusp.Tube
end
