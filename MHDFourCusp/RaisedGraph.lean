import MHDFourCusp.RegionalSpacing
import MHDFourCusp.GraphTime

/-!
# Raising one plateau of the common earlier graph

The support has radius w/(2ε), strictly inside the plateau of radius
w/ε. The gain has slope at most 1/4. This is enough to leave a strict
margin for backward cones of speed two.

The old graph is flat for a full distance w/ε from each foreign center.
Using the nearest edge of that plateau, instead of its center, gives
the spare distance needed to exclude each foreign strip.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized Family
open PlaneFlow (Slope)
open scoped ContDiff

variable {R S : ℝ → ℝ} {ε η w θ x t : ℝ} {i j : Family}

/-- Affine interpolation in physical time. -/
def stage (R S : ℝ → ℝ) (θ x : ℝ) := R x + θ * (S x - R x)

theorem stage_eq (R S : ℝ → ℝ) (θ x : ℝ) :
    stage R S θ x = GraphTime.interpolate R S (θ,x) := rfl

@[simp] theorem stage_zero (R S : ℝ → ℝ) : stage R S 0 = R := by
  ext x
  simp [stage]

@[simp] theorem stage_one (R S : ℝ → ℝ) : stage R S 1 = S := by
  ext x
  simp [stage]

theorem stage_smooth (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (Function.uncurry (stage R S)) :=
  (hR.comp contDiff_snd).add (contDiff_fst.mul ((hS.comp contDiff_snd).sub (hR.comp contDiff_snd)))

theorem stage_slope (hR : Slope R) (hS : Slope S) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Slope (stage R S θ) := by
  intro x y
  unfold stage
  linarith only [mul_le_mul_of_nonneg_left (hR x y) (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left (hS x y) hθ.1]

theorem stage_mono {a b : ℝ} (hs : ∀ y, R y ≤ S y) (hab : a ≤ b) (x : ℝ) :
    stage R S a x ≤ stage R S b x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (hs x)))

private theorem height_gain {r c : ℝ} (hη : 0 < η) (hw : 64*η < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 2*η) ∧
      (∀ x y, f x - f y ≤ 1/4 * |x-y|) ∧
      (∀ x, |x-c| ≤ r/4 → f x = 2*η) ∧ (∀ x, r/2 ≤ |x-c| → f x = 0) := by
  let φ : Smoothing.Kernel := ⟨r/32,r/16,by linarith,by linarith⟩
  let g := fun x : ℝ => min (2*η) (max 0 ((7*r/16 - |x-c|)/4))
  have hc : Continuous g := by unfold g; fun_prop
  have hb (x) : 0 ≤ g x ∧ g x ≤ 2*η :=
    ⟨le_min (by positivity) (le_max_left _ _),min_le_left _ _⟩
  have hg (x y : ℝ) : g x - g y ≤ 1/4 * |x-y| := by
    unfold g
    rw [sub_le_iff_le_add,add_min]
    refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))) ?_
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · exact add_nonneg (by positivity) (le_max_left _ _)
    · have h := abs_sub_le y x c
      rw [abs_sub_comm y x] at h
      linarith only [h,le_max_right (0:ℝ) ((7*r/16 - |y-c|)/4)]
  refine ⟨_,Smoothing.smooth φ hc,Smoothing.bounds φ hc hb,Smoothing.slope φ hc hg,?_,?_⟩
  · intro x hx
    apply Smoothing.flat
    intro y hy
    change |y-x| < r/16 at hy
    exact min_eq_left (le_trans (by linarith [abs_sub_le y x c] :
      2*η ≤ (7*r/16 - |y-c|)/4) (le_max_right _ _))
  · intro x hx
    apply Smoothing.flat
    intro y hy
    change |y-x| < r/16 at hy
    rw [abs_sub_comm] at hy
    unfold g
    rw [max_eq_left (by linarith [abs_sub_le x y c] : (7*r/16 - |y-c|)/4 ≤ 0),
      min_eq_right (by positivity : 0 ≤ 2*η)]

private theorem slope_gain {r c u : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hR : ContDiff ℝ ∞ R) (hs : Slope R) (hc : ∀ x, |x-c| ≤ r → R x = u)
    (hf : ContDiff ℝ ∞ f) (hg : ∀ x y, f x - f y ≤ 1/4 * |x-y|)
    (ho : ∀ x, r/2 ≤ |x-c| → f x = 0) : Slope (fun x => R x + f x) := by
  have hd (x : ℝ) : ‖deriv (fun y => R y + f y) x‖ ≤ 1/2 := by
    apply norm_deriv_le_of_lip' (by norm_num)
    have ha : ContinuousAt (fun y : ℝ => |y-c|) x :=
      (continuousAt_id.sub continuousAt_const).abs
    by_cases hx : |x-c| < r
    · filter_upwards [ha.eventually_lt continuousAt_const hx] with y hy
      rw [hc x hx.le,hc y hy.le,add_sub_add_left_eq_sub,Real.norm_eq_abs,Real.norm_eq_abs]
      have h := hg x y
      rw [abs_sub_comm x y] at h
      exact abs_sub_le_iff.mpr ⟨by linarith [hg y x,abs_nonneg (y-x)],
        by linarith [abs_nonneg (y-x)]⟩
    · have hx' : r/2 < |x-c| := by linarith
      filter_upwards [continuousAt_const.eventually_lt ha hx'] with y hy
      rw [ho x hx'.le,ho y hy.le,add_zero,add_zero,Real.norm_eq_abs,Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨hs y x,(abs_sub_comm x y) ▸ hs x y⟩
  intro x y
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hR.add hf).differentiable (by simp) x)
    (fun x _ => hd x) (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem time_ne {i j : Family} (h : i ≠ j) : i.τ ≠ j.τ := by
  obtain ⟨ha,hb,hc⟩ := time_order
  intro he
  cases i <;> cases j <;> first | exact h rfl | linarith

private theorem corrected_margin (η : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ i, (timingData i).time ε + η ≤ 2*leftFast.τ/ε) ∧
      (∀ i j, i ≠ j → (timingData i).time ε ≠ (timingData j).time ε) := by
  let f (i : Family) (e : ℝ) := i.τ + (timingData i).σ * e
  have hf (i) : Continuous (f i) := continuous_const.add (continuous_const.mul continuous_id)
  have hi (i) : f i 0 = i.τ := by simp [f]
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, f i e + η*e < 2*leftFast.τ := by
    apply eventually_all.mpr
    intro i
    apply ((hf i).add (continuous_const.mul continuous_id)).continuousAt.eventually_lt
      continuousAt_const
    simpa [hi] using PlaneRoof.upper_time i
  have hj : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i j, i ≠ j → f i e ≠ f j e := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hne : f i 0 - f j 0 ≠ 0 := by rw [hi,hi]; exact sub_ne_zero.mpr (time_ne h)
    filter_upwards [((hf i).sub (hf j)).continuousAt.eventually_ne hne] with e he _
    exact sub_ne_zero.mp he
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds ht,
    eventually_nhdsWithin_of_eventually_nhds hj] with ε hε hL hs
  change 0 < ε at hε
  have h (i) : (timingData i).time ε * ε = f i ε := by
    rw [Localization.Profile.time,add_mul,div_mul_cancel₀ _ hε.ne']
    rfl
  constructor
  · intro i
    rw [le_div_iff₀ hε,add_mul,h]
    exact (hL i).le
  · intro i j hij he
    exact hs i j hij (by rw [← h,← h,he])

/-- The geometric estimates on an interpolated graph T. The old graph
R and the predicted centers are independent of the interpolation parameter. -/
structure RaisedStage (ε η w : ℝ) (i : Family) (R : ℝ → ℝ) (θ : ℝ) (T : ℝ → ℝ) : Prop where
  base : EarlierGraph ε η w R
  pos : 0 < ε
  delay : 0 < η
  wide : 64*η < w/ε
  fraction : θ ∈ Icc (0:ℝ) 1
  distinct : ∀ i j, i ≠ j → (timingData i).time ε ≠ (timingData j).time ε
  smooth : ContDiff ℝ ∞ T
  slope : Slope T
  lower : ∀ x, R x ≤ T x
  upper : ∀ x, T x ≤ R x + 2*η*θ
  top : ∀ x, T x ≤ 2*leftFast.τ/ε
  gain : ∀ x y, T x - R x - (T y - R y) ≤ 1/4 * |x-y|
  outside : ∀ x, w/(2*ε) ≤ |x-(timingData i).position ε| → T x = R x
  core : ∀ x, |x-(timingData i).position ε| ≤ w/(4*ε) → T x = R x + 2*η*θ

abbrev RaisedGraph (ε η w : ℝ) (i : Family) (R S : ℝ → ℝ) :=
  RaisedStage ε η w i R 1 S

/-- Raise at any one of the four centers. The smallness threshold
is uniform over all earlier graphs for these parameters. -/
theorem raise_graph (hη : 0 < η) (hw : 0 < w) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ R, EarlierGraph ε η w R → ∀ i, ∃ S, RaisedGraph ε η w i R S := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), 64*η*ε < w :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using hw)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h,
    corrected_margin η] with ε hε hh hm R hr i
  change 0 < ε at hε
  have wide := (lt_div_iff₀ hε).mpr hh
  have hp : 0 < w/ε := by positivity
  obtain ⟨f,hf,hb,hg,hi,ho⟩ := height_gain (c := (timingData i).position ε) hη wide
  have slope := slope_gain hp hr.1.smooth hr.1.slope (hr.1.plateau i) hf hg ho
  refine ⟨fun x => R x + f x,hr,hε,hη,wide,⟨zero_le_one,le_rfl⟩,hm.2,hr.1.smooth.add hf,
    slope,fun x => le_add_of_nonneg_right (hb x).1,?_,?_,?_,?_,?_⟩
  · intro x
    rw [mul_one]
    exact add_le_add le_rfl (hb x).2
  · intro x
    rcases le_or_gt (w/ε/2) |x-(timingData i).position ε| with hx | hx
    · rw [ho x hx,add_zero]
      exact (hr.1.bounds x).2
    · rw [hr.1.plateau i x (by linarith)]
      linarith only [(hm.1 i),(hb x).2]
  · intro x y
    simpa only [add_sub_cancel_left] using hg x y
  · intro x hx
    rw [ho x (by rwa [div_div,mul_comm ε]),add_zero]
  · intro x hx
    rw [hi x (by rwa [div_div,mul_comm ε]),mul_one]

namespace RaisedStage

variable {T : ℝ → ℝ}

/-- Interpolate the final and initial roofs without any loss at the edges. -/
theorem stage (h : RaisedGraph ε η w i R S) (hθ : θ ∈ Icc (0:ℝ) 1) :
    RaisedStage ε η w i R θ (Regional.stage R S θ) := by
  have hR := h.base.1.smooth
  have hh : ContDiff ℝ ∞ (Regional.stage R S θ) :=
    hR.add (contDiff_const.mul (h.smooth.sub hR))
  refine ⟨h.base,h.pos,h.delay,h.wide,hθ,h.distinct,hh,stage_slope h.base.1.slope h.slope hθ,
    ?_,?_,?_,?_,?_,?_⟩
  · intro x
    simpa using stage_mono h.lower hθ.1 x
  · intro x
    unfold Regional.stage
    linarith only [mul_le_mul_of_nonneg_left (h.upper x) hθ.1]
  · intro x
    exact (show Regional.stage R S θ x ≤ S x by simpa using stage_mono h.lower hθ.2 x).trans
      (h.top x)
  · intro x y
    unfold Regional.stage
    linarith only [mul_le_mul_of_nonneg_left (h.gain x y) hθ.1,
      mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg (x-y))]
  · intro x hx
    simp [Regional.stage,h.outside x hx]
  · intro x hx
    rw [Regional.stage,h.core x hx]
    ring

theorem width (h : RaisedStage ε η w i R θ T) : 0 < w/ε := by
  linarith only [h.wide,h.delay]

theorem positive (h : RaisedStage ε η w i R θ T) (x : ℝ) : 0 < T x :=
  (h.base.2.positive x 0).trans_le (h.lower x)

theorem tail (h : RaisedStage ε η w i R θ T) :
    ∃ D, ∀ x, D ≤ |x| → T x = rightFast.τ/2/ε := by
  obtain ⟨D,hd⟩ := h.base.1.tail
  refine ⟨max D (|(timingData i).position ε|+w/(2*ε)),fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  have ha := abs_sub_le x ((timingData i).position ε) 0
  rw [sub_zero,sub_zero] at ha
  exact (h.outside x (by linarith only [ha,h₂])).trans (hd x h₁)

theorem plateau (h : RaisedStage ε η w i R θ T)
    (hx : |x-(timingData i).position ε| ≤ w/(4*ε)) :
    T x = (timingData i).time ε - η + 2*η*θ := by
  rw [h.core x hx,h.base.1.plateau i]
  rw [← mul_comm ε 4,← div_div] at hx
  linarith only [hx,h.width]

theorem foreign (h : RaisedStage ε η w i R θ T) (hne : j ≠ i)
    (hx : |x-(timingData j).position ε| ≤ w/ε) : T x = (timingData j).time ε - η := by
  have e := h.base.1.plateau j x hx
  have hf : w/ε < |x-(timingData i).position ε| := by
    by_contra! he
    exact h.distinct j i hne (sub_left_inj.mp (e.symm.trans (h.base.1.plateau i x he)))
  rw [h.outside x (by rw [← mul_comm ε 2,← div_div]; linarith only [hf,h.width]),e]

theorem graph (h : RaisedStage ε η w i R θ T) :
    PlaneRoof.Graph (fun j => if j = i then (timingData i).time ε - η + 2*η*θ
      else (timingData j).time ε - η) (fun j => (timingData j).position ε)
      (rightFast.τ/2/ε) (2*leftFast.τ/ε) (w/(4*ε)) T := by
  refine ⟨h.smooth,fun x => ⟨(h.base.1.bounds x).1.trans (h.lower x),h.top x⟩,h.slope,?_,h.tail⟩
  intro j x hx
  split
  · rename_i he
    subst j
    exact h.plateau hx
  · rename_i he
    apply h.foreign he
    rw [← mul_comm ε 4,← div_div] at hx
    linarith only [hx,h.width]

theorem admissible (h : RaisedStage ε η w i R θ T) :
    Cauchy.Admissible (fun x _ => T x) :=
  h.graph.admissible (div_pos (half_pos rightFast.τ_pos) h.pos)

/-- Every point above the previous plateau lies in a fixed time window.
The right endpoint is included to handle sequences approaching the roof. -/
theorem window (h : RaisedStage ε η w i R θ T)
    (hx : R x < T x) (ht : R x ≤ t) (ht' : t ≤ T x) :
    |x - (timingData i).position ε| < w/(2*ε) ∧
      R x = (timingData i).time ε - η ∧
      t ≤ (timingData i).time ε - η + 2*η*θ ∧ |t - (timingData i).time ε| ≤ η := by
  have h₁ : |x - (timingData i).position ε| < w/(2*ε) :=
    lt_of_not_ge fun he => hx.ne (h.outside x he).symm
  have h₂ : R x = (timingData i).time ε - η := by
    apply h.base.1.plateau i
    rw [← mul_comm ε 2,← div_div] at h₁
    linarith only [h₁,h.width]
  have h₃ := ht'.trans (h.upper x)
  rw [h₂] at h₃ ht
  have h₄ := mul_le_mul_of_nonneg_left h.fraction.2 (mul_pos two_pos h.delay).le
  exact ⟨h₁,h₂,h₃,abs_le.mpr ⟨by linarith only [ht],by linarith only [h₃,h₄]⟩⟩

/-- The width of the foreign plateau gives a full extra distance w/ε.
The estimate also holds for points on a rising transition. -/
theorem foreign_gap (h : RaisedStage ε η w i R θ T) (hne : j ≠ i) (hx : R x < T x) :
    2*|(timingData i).time ε - (timingData j).time ε| + w/ε ≤
      |x-(timingData j).position ε| := by
  let c := (timingData j).position ε
  have e := (h.window hx le_rfl hx.le).2.1
  have hd : w/ε < |x-c| := by
    by_contra! he
    exact h.distinct j i hne (sub_left_inj.mp ((h.base.1.plateau j x he).symm.trans e))
  obtain ⟨y,hy,hl⟩ : ∃ y : ℝ, |y-c| ≤ w/ε ∧ |x-y| + w/ε = |x-c| := by
    rcases le_total x c with h₁|h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at hd ⊢
      refine ⟨c-w/ε,?_,?_⟩
      · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos h.width]
      · rw [abs_of_nonpos (by linarith only [hd] : x-(c-w/ε) ≤ 0)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at hd ⊢
      refine ⟨c+w/ε,?_,?_⟩
      · rw [add_sub_cancel_left,abs_of_pos h.width]
      · rw [abs_of_nonneg (by linarith only [hd] : 0 ≤ x-(c+w/ε))]; ring
  have hy' := h.base.1.plateau j y hy
  have a := h.base.1.slope x y
  have b := h.base.1.slope y x
  rw [e,hy'] at a b
  rw [abs_sub_comm y x] at b
  have hab : |(timingData i).time ε - (timingData j).time ε| ≤ 1/2 * |x-y| :=
    abs_sub_le_iff.mpr ⟨by linarith only [a],by linarith only [b]⟩
  change _ ≤ |x-c|
  linarith only [hl,hab]

theorem foreign_distance (h : RaisedStage ε η w i R θ T) (hne : j ≠ i)
    (hx : R x < T x) (ht : R x ≤ t) (ht' : t ≤ T x) :
    2*|t - (timingData j).time ε| + w/(2*ε) < |x - (timingData j).position ε| := by
  rw [← mul_comm ε 2,← div_div]
  linarith only [h.foreign_gap hne hx,(h.window hx ht ht').2.2.2,
    abs_sub_le t ((timingData i).time ε) ((timingData j).time ε),h.wide,h.delay]

/-- A speed-two cone from strictly inside the new layer above the
plateau stays in its positive part down to the old plateau. -/
theorem cone {s y : ℝ} (h : RaisedStage ε η w i R θ T) (ht : t < T x)
    (hs : R x ≤ s) (hst : s ≤ t) (hy : |x-y| ≤ 2*(t-s)) :
    R y = R x ∧ R y < T y ∧ s < T y := by
  have hx := lt_of_le_of_lt (hs.trans hst) ht
  obtain ⟨h₁,e,h₂,_⟩ := h.window hx (hs.trans hst) ht.le
  rw [← mul_comm ε 2,← div_div] at h₁
  have hd := mul_le_mul_of_nonneg_left h.fraction.2 (mul_pos two_pos h.delay).le
  have hg := abs_sub_le y x ((timingData i).position ε)
  rw [abs_sub_comm y x] at hg
  have h₃ : |y-(timingData i).position ε| ≤ w/ε := by
    linarith only [hs,hy,h₁,e,h₂,hd,hg,h.wide,h.delay]
  have he := (h.base.1.plateau i y h₃).trans e.symm
  have hl : s < T y := by linarith only [h.slope x y,ht,hy]
  exact ⟨he,he.trans_le hs |>.trans_lt hl,hl⟩

end RaisedStage

end MHDFourCusp.Regional
end
