import MHDFourCusp.BootstrapRegion

/-!
# Uniqueness in a common backward cone for plane MHD

Take the difference of two coplanar solutions and project onto the four
eigenrows of the first solution. Along each characteristic the derivatives
of the difference cancel. On a compact cone the remaining coefficients
are bounded. A strict exponential comparison in the cone then gives
uniqueness, including agreement of characteristic charts at interior
events. No uniform bound on derivatives as the graph grows is needed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.PlaneRays
open Set Filter Topology MHD MHD.PlaneBlock PlaneFlow
open MHD.PlaneEquations (SolutionAt)
open scoped ContDiff

variable {U V : Profile} {K K' : Set State} {R T : ℝ → ℝ} {b : ℝ} {z y : Point}

namespace Difference

def mode (i : Family) (U V : Profile) (z : Point) :=
  magnetosonicRow i (U z) (U z - V z)

def variation (i : Family) (U : Profile) (z : Point) : Row :=
  fderiv ℝ (magnetosonicRow i) (U z) (fderiv ℝ U z (1,speed U i z))

def source (i : Family) (U V : Profile) (z : Point) :=
  variation i U z (U z - V z) + magnetosonicRow i (U z)
    ((longitudinal (V z) - longitudinal (U z)) (fderiv ℝ V z (0,1)))

theorem mode_smooth (hu : SolutionAt b U z) (hv : SolutionAt b V z) (i : Family) :
    ContDiffAt ℝ 2 (mode i U V) z :=
  (((magnetosonicRow_smooth i hu.admissible).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
    z hu.smooth).clm_apply (hu.smooth.sub hv.smooth)

private theorem char_split (U : Profile) (z : Point) (c : ℝ) :
    fderiv ℝ U z (1,c) = fderiv ℝ U z (1,0) + c • fderiv ℝ U z (0,1) := by
  rw [show ((1:ℝ),c) = ((1:ℝ),(0:ℝ)) + c • ((0:ℝ),(1:ℝ)) by simp, map_add, map_smul]

theorem equation (hu : SolutionAt b U z) (hv : SolutionAt b V z) (i : Family) :
    fderiv ℝ (mode i U V) z (1,speed U i z) = source i U V z := by
  have hm := (hu.row_diff i).hasFDerivAt.comp z hu.diff.hasFDerivAt
  have h := hm.clm_apply (hu.diff.hasFDerivAt.sub hv.diff.hasFDerivAt)
  simp only [Function.comp_def] at h
  unfold mode source
  rw [h.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, add_comm]
  congr 1
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, char_split U z _, char_split V z _,
    hu.ambient.self_of_nhds, hv.ambient.self_of_nhds]
  simp only [Function.comp_apply, map_sub, map_add, map_neg, map_smul, smul_eq_mul,
    magnetosonicRow_eigen i hu.admissible, speed]
  ring

theorem tangent_diff (hu : SolutionAt b U z) (hv : SolutionAt b V z) :
    U z - V z ∈ tangent := by
  obtain ⟨bu,su,vu,mu⟩ := hu.plane.self_of_nhds
  obtain ⟨bv,sv,vv,mv⟩ := hv.plane.self_of_nhds
  simp [mem_tangent,PiLp.sub_apply,bu,su,vu,mu,bv,sv,vv,mv]

theorem norm_le (hu : SolutionAt b U z) (hv : SolutionAt b V z) {d : ℝ}
    (h : ∀ i, |mode i U V z| ≤ d) :
    ‖U z - V z‖ ≤ (∑ j, ‖column j (U z)‖) * d := by
  rw [decompose hu.admissible hu.plane.self_of_nhds.2.2.2 (tangent_diff hu hv),
    Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

variable {S : Set Point}

theorem symbol_bound (hc : IsCompact S)
    (hu : ∀ z ∈ S, SolutionAt b U z) (hv : ∀ z ∈ S, SolutionAt b V z) :
    ∃ M ≥ (0:ℝ), ∀ z ∈ S,
      ‖longitudinal (V z) - longitudinal (U z)‖ ≤ M * ‖U z - V z‖ := by
  let f := fun p : Point × ℝ => (1-p.2) • U p.1 + p.2 • V p.1
  let L := S ×ˢ Icc (0:ℝ) 1
  have hf : ContinuousOn f L := by
    intro p hp
    have h₁ := (hu _ hp.1).diff.continuousAt.comp (f := Prod.fst) continuousAt_fst
    have h₂ := (hv _ hp.1).diff.continuousAt.comp (f := Prod.fst) continuousAt_fst
    exact (((continuousAt_const.sub continuousAt_snd).smul h₁).add
      (continuousAt_snd.smul h₂)).continuousWithinAt
  have ho : f '' L ⊆ Ω := by
    rintro _ ⟨⟨z,s⟩,⟨hz,hs⟩,rfl⟩
    have h₁ : 0 < U z MHD.p := (hu z hz).admissible.1
    have h₂ : 0 < V z MHD.p := (hv z hz).admissible.1
    have h₃ : s ∈ Icc (0:ℝ) 1 := hs
    change 0 < ((1-s) • U z + s • V z) MHD.p
    simp only [PiLp.add_apply, PiLp.smul_apply,smul_eq_mul]
    rcases h₃.1.eq_or_lt with he | hp
    · rw [← he, zero_mul,sub_zero,one_mul,add_zero]; exact h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₃.2) h₁.le) (mul_pos hp h₂)
  have hD : ContinuousOn (fderiv ℝ longitudinal) (f '' L) := by
    intro u hu'
    exact ((symbol_smooth 0 (ho hu')).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hl : IsCompact L := hc.prod isCompact_Icc
  have hk : IsCompact (f '' L) := hl.image_of_continuousOn hf
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ longitudinal) hD
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro z hz
  have hi : segment ℝ (U z) (V z) ⊆ f '' L := by
    rw [segment_eq_image]
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨(z,s),⟨hz,hs⟩,rfl⟩
  rw [norm_sub_rev (U z)]
  exact (convex_segment (U z) (V z)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := longitudinal)
    (fun u h => (symbol_smooth 0 (ho (hi h))).differentiableAt (by simp))
    (fun u h => (hM u (hi h)).trans (le_abs_self M))
    (left_mem_segment ..) (right_mem_segment ..)

def cost (M : ℝ) (i : Family) (U V : Profile) (z : Point) : ℝ :=
  (‖variation i U z‖ + ‖magnetosonicRow i (U z)‖ * M * ‖fderiv ℝ V z (0,1)‖) *
    (∑ j, ‖column j (U z)‖)

theorem cost_continuous (hu : SolutionAt b U z) (hv : SolutionAt b V z) (M : ℝ) (i : Family) :
    ContinuousAt (cost M i U V) z := by
  have hs := (eigenvalue_smooth i hu.admissible).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hg : ContDiffAt ℝ 1 (fun y : Point => ((1:ℝ),speed U i y)) z :=
    contDiffAt_const.prodMk ((hs.comp z hu.smooth).of_le (by decide))
  have hd := (hu.smooth.fderiv_right (by decide)).clm_apply hg
  have hr := magnetosonicRow_smooth i hu.admissible
  have hm := (hr.fderiv_right (m := 1) (by decide)).comp z
    (hu.smooth.of_le (by decide))
  have ha : ContinuousAt (variation i U) z := (hm.clm_apply hd).continuousAt
  have hb := (hr.continuousAt.comp hu.diff.continuousAt).norm
  have h₁ := ((hv.smooth.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))).continuousAt
  have h₂ : ContinuousAt (fun y => ∑ j, ‖column j (U y)‖) z :=
    tendsto_finset_sum _ fun j _ =>
      ((column_smooth j hu.admissible).continuousAt.comp hu.diff.continuousAt).norm.tendsto
  exact (ha.norm.add ((hb.mul continuousAt_const).mul h₁.norm)).mul h₂

theorem source_le (hu : SolutionAt b U z) (hv : SolutionAt b V z)
    {d M : ℝ} (hm : 0 ≤ M)
    (hM : ‖longitudinal (V z) - longitudinal (U z)‖ ≤ M * ‖U z - V z‖)
    (h : ∀ j, |mode j U V z| ≤ d) (i : Family) :
    |source i U V z| ≤ cost M i U V z * d := by
  let w := fderiv ℝ V z (0,1)
  let A := longitudinal (V z) - longitudinal (U z)
  let ℓ := magnetosonicRow i (U z)
  have hh : ‖A w‖ ≤ M * ‖U z - V z‖ * ‖w‖ :=
    (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have he := (ℓ.le_opNorm (A w)).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ((add_le_add ((variation i U z).le_opNorm _) he).trans ?_)
  calc
    _ = (‖variation i U z‖ + ‖ℓ‖ * M * ‖w‖) * ‖U z - V z‖ := by ring
    _ ≤ (‖variation i U z‖ + ‖ℓ‖ * M * ‖w‖) * ((∑ j, ‖column j (U z)‖) * d) :=
      mul_le_mul_of_nonneg_left (norm_le hu hv h) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem source_bound (hc : IsCompact S)
    (hu : ∀ z ∈ S, SolutionAt b U z) (hv : ∀ z ∈ S, SolutionAt b V z) :
    ∃ C : ℝ, ∀ z ∈ S, ∀ d : ℝ, (∀ j, |mode j U V z| ≤ d) →
      ∀ i, |source i U V z| ≤ C * d := by
  obtain ⟨M,hm,hM⟩ := symbol_bound hc hu hv
  choose c hc' using fun i => hc.exists_bound_of_continuousOn
    (f := cost M i U V)
    (fun z hz => (cost_continuous (hu z hz) (hv z hz) M i).continuousWithinAt)
  refine ⟨∑ i, |c i|, ?_⟩
  intro z hz d hd i
  refine (source_le (hu z hz) (hv z hz) hm (hM z hz) hd i).trans
    (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (hd .rightFast)))
  have hh := hc' i z hz
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (hh.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))

/-- Compare a scalar trace to a small exponential barrier. The initial
gap survives up to the endpoint. -/
private theorem compare {f g : ℝ → ℝ} {t C δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hf : f 0 = 0) (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Ico 0 t, |g s| ≤ C * (δ * Real.exp (C*s))) :
    |f t| < δ * Real.exp (C*t) := by
  let B := fun s => δ * Real.exp (C*s) - δ
  have he (s) : HasDerivAt B (C * (δ * Real.exp (C*s))) s := by
    have h := ((((hasDerivAt_id' s).const_mul C).exp).const_mul δ).sub_const δ
    convert h using 1
    ring
  have h₀ : ‖f 0‖ ≤ B 0 := by simp [B,hf]
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun s hs => (hd _ hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd _ (Ico_subset_Icc_self hs)).hasDerivWithinAt) h₀
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s _ => (he s).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans_lt (sub_lt_self _ hδ)

end Difference

open Difference

/-- Uniqueness at one event only uses equality of the initial traces
on the base of its backward cone. -/
theorem Background.agree_of_physical (h : Background R U b K) (ks : Slope T)
    (kp : ∀ p, Below T p → SolutionAt b V p)
    (hz : Below R z) (hz' : Below T z)
    (hi : ∀ x : ℝ, (0,x) ∈ cone z → U (0,x) = V (0,x)) :
    U z = V z := by
  have hb (y) (hy : y ∈ cone z) := hz.cone_subset h.slope hy
  have hv (y) (hy : y ∈ cone z) := hz'.cone_subset ks hy
  obtain ⟨C,hC⟩ := source_bound (compact_cone z)
    (fun y hy => h.physical y (hb y hy)) (fun y hy => kp y (hv y hy))
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∀ i, |mode i U V z| < δ * Real.exp (C*z.1) := by
    apply Bootstrap.cone_induction (r := 0) le_rfl hz.1
      (fun y => ∀ i, |mode i U V y| < δ * Real.exp (C*y.1))
    · intro y hy hh
      refine eventually_all.mpr fun i => ?_
      have hm := mode_smooth (h.physical _ (hb y hy.1)) (kp _ (hv y hy.1)) i
      exact hm.continuousAt.abs.eventually_lt
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_fst).rexp) (hh i)
    · intro y hy hprev i
      have hr := hb y hy.1
      have hs (s) (hh : s ∈ Icc 0 y.1) : event U i y s ∈ cone z :=
        cone_mono hy.1 (h.event_cone i hr hh)
      have ht (s) (hh : s ∈ Icc 0 y.1) :
          HasDerivAt (fun v => mode i U V (event U i y v)) (source i U V (event U i y s)) s := by
        have h₁ := h.physical _ (hb _ (hs s hh))
        have h₂ := kp _ (hv _ (hs s hh))
        rw [← equation h₁ h₂]
        exact ((mode_smooth h₁ h₂ i).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
          (f := event U i y) s ((hasDerivAt_id' s).prodMk (h.ray_ode i hr hh))
      have h₀ : mode i U V (event U i y 0) = 0 := by
        have he : U (event U i y 0) = V (event U i y 0) :=
          hi _ (hs _ (left_mem_Icc.mpr hy.2))
        rw [mode,he,sub_self,map_zero]
      have hq (s) (hh : s ∈ Ico 0 y.1) :
          |source i U V (event U i y s)| ≤ C * (δ * Real.exp (C*s)) :=
        hC _ (hs s (Ico_subset_Icc_self hh)) _
          (fun j => (hprev _ ⟨h.event_cone i hr (Ico_subset_Icc_self hh), hh.1⟩ hh.2 j).le) i
      have he := Difference.compare hδ hy.2 h₀ ht hq
      rwa [h.event_end i hr] at he
  have hzero (i : Family) : mode i U V z = 0 := by
    by_contra he
    have hp := Real.exp_pos (C*z.1)
    have hh := hsmall _ (div_pos (abs_pos.mpr he) hp) i
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    exact (lt_irrefl _) hh
  apply sub_eq_zero.mp
  rw [decompose (h.physical z hz).admissible (h.physical z hz).plane.self_of_nhds.2.2.2
    (tangent_diff (h.physical z hz) (kp z hz'))]
  exact Finset.sum_eq_zero fun i _ => by
    change mode i U V z • _ = _
    rw [hzero,zero_smul]

theorem Background.agree (h : Background R U b K) (k : Background T V b K')
    (hz : Below R z) (hz' : Below T z)
    (hi : ∀ x : ℝ, (0,x) ∈ cone z → U (0,x) = V (0,x)) :
    U z = V z :=
  h.agree_of_physical k.slope k.physical hz hz' hi

theorem Background.open_below (h : Background R U b K) (hz : Below R z) (ht : 0 < z.1) :
    ∀ᶠ y in 𝓝 z, Below R y := by
  have hc : Continuous R := by
    apply LipschitzWith.continuous (K := 1/2)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    norm_num
    exact abs_sub_le_iff.mpr ⟨h.slope _ _, (abs_sub_comm y x) ▸ h.slope y x⟩
  filter_upwards [continuousAt_fst.tendsto.eventually (lt_mem_nhds ht),
    continuousAt_fst.eventually_lt (hc.continuousAt.comp continuousAt_snd) hz.2] with y h₁ h₂
  exact ⟨le_of_lt h₁,h₂⟩

theorem Background.field_germ (h : Background R U b K) (k : Background T V b K')
    (hz : Below R z) (hz' : Below T z) (ht : 0 < z.1)
    (hi : ∀ x : ℝ, U (0,x) = V (0,x)) : U =ᶠ[𝓝 z] V := by
  filter_upwards [h.open_below hz ht,k.open_below hz' ht] with y h₁ h₂
  exact h.agree k h₁ h₂ (fun x _ => hi x)

theorem Background.label_eq (h : Background R U b K) (k : Background T V b K')
    (hz : Below R z) (hz' : Below T z) (hi : ∀ x : ℝ, U (0,x) = V (0,x)) (i : Family) :
    α U i z = α V i z := by
  have h₁ (s) (hs : s ∈ Icc 0 z.1) : Below T (event U i z s) :=
    hz'.cone_subset k.slope (h.event_cone i hz hs)
  have hr : Runs (speed V i) (Y U i z) 0 z.1 := by
    refine ⟨fun s hs => (h.ray_ode i hz hs).continuousAt.continuousWithinAt,?_⟩
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have he := h.agree k (h.event_below i hz hs') (h₁ s hs') (fun x _ => hi x)
    have hd := h.ray_ode i hz hs'
    change HasDerivAt _ (eigenvalue i (U (event U i z s))) s at hd
    rw [he] at hd
    exact hd
  have he := (k.velocity i).unique hz' hr h₁ ((h.velocity i).at_end hz)
    (left_mem_Icc.mpr hz.1)
  rwa [Y,(h.velocity i).initial hz,(k.velocity i).initial hz'] at he

/-- Two forward charts agree as germs, so all derivatives agree as well. -/
theorem Background.chart_germ (h : Background R U b K) (k : Background T V b K')
    (hz : Below R z) (hz' : Below T z) (ht : 0 < z.1)
    (hi : ∀ x : ℝ, U (0,x) = V (0,x)) (i : Family) :
    X U i =ᶠ[𝓝 (z.1,α U i z)] X V i := by
  have tr := (h.velocity i).travel hz
  have hg : ContinuousAt (Interaction.graph (X U i)) (z.1,α U i z) :=
    continuousAt_fst.prodMk tr.smooth.continuousAt
  have he : Interaction.graph (X U i) (z.1,α U i z) = z := h.event_end i hz
  have ht' := hg.tendsto
  rw [he] at ht'
  filter_upwards [tr.near, ht'.eventually (h.open_below hz ht),
    ht'.eventually (k.open_below hz' ht)] with y hy h₁ h₂
  have ha := h.label_eq k h₁ h₂ hi i
  have ha' : α U i (Interaction.graph (X U i) y) = y.2 := hy.label_eq
  rw [ha'] at ha
  have hb : X V i (y.1,α V i (Interaction.graph (X U i) y)) = X U i y :=
    (k.velocity i).at_end h₂
  rw [← ha] at hb
  exact hb.symm

/-- Every label reaches every slice contained in the graph. The inverse
label is continuous and differs from position by at most twice the time. -/
theorem Background.forward (h : Background R U b K) (i : Family) {t : ℝ}
    (ht : 0 ≤ t) (ht' : ∀ x, t < R x) (a : ℝ) :
    α U i (t,X U i (t,a)) = a ∧ Travel (speed U i) t a (X U i (t,a)) := by
  have hz (x) : Below R (t,x) := ⟨ht,ht' x⟩
  have hc : Continuous (fun x => α U i (t,x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.inverse i (hz x)).1.continuousAt.comp (f := fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)
  have hb (x) : |α U i (t,x) - x| ≤ 2*t := by
    have hh := (h.event_cone i (hz x) (left_mem_Icc.mpr ht)).2
    change |ray (speed U i) (t,x) 0 - x| ≤ 2*(t-0) at hh
    rwa [(h.velocity i).initial (hz x),sub_zero] at hh
  have hr : a - 2*t ≤ a + 2*t := by linarith
  have hl : α U i (t,a - 2*t) ≤ a := by linarith [(abs_sub_le_iff.mp (hb (a-2*t))).1]
  have hu : a ≤ α U i (t,a + 2*t) := by linarith [(abs_sub_le_iff.mp (hb (a+2*t))).2]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hr hc.continuousOn (show a ∈
    Icc (α U i (t,a - 2*t)) (α U i (t,a + 2*t)) from ⟨hl,hu⟩)
  have tr : Travel (speed U i) t (α U i (t,x)) x := (h.velocity i).travel (hz x)
  change α U i (t,x) = a at hx
  rw [hx] at tr
  have he : X U i (t,a) = x := tr.position_eq
  rw [he]
  exact ⟨hx,tr⟩

theorem Background.forward_characteristic (h : Background R U b K) (i : Family) {t : ℝ}
    (ht : 0 ≤ t) (ht' : ∀ x, t < R x) (a : ℝ) :
    PlaneEquations.CharacteristicAt i U (X U i) (t,a) := by
  have hc := h.characteristic i (p := (t,X U i (t,a))) ⟨ht,ht' _⟩
  rwa [(h.forward i ht ht' a).1] at hc

end MHDFourCusp.PlaneRays
end

