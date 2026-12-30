import MHDFourCusp.RaisedGraph
import MHDFourCusp.RegularMixed

/-!
# The actual principal strip on a raised graph

On every regular graph the state converges uniformly to rest. The
velocity band then locates each inverse label up to an arbitrarily
small multiple of 1/ε. At the edges of a horizontal subinterval of
the raised core, the two labels bracket the entire fixed interval
[-A,A]. This gives forward coverage by a one-dimensional intermediate
value argument, even when the full time slice is unavailable.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized Family
open PlaneFlow (Below Point Travel)
open PlaneRays (X α Background)
open scoped ContDiff

variable {ε η w θ A t a : ℝ} {i j : Family} {R T : ℝ → ℝ} {U : PlaneRays.Profile}
  {z : Point}

/-- The error is measured relative to the full plateau radius. The
constant A in this estimate is arbitrary and fixed before ε. -/
structure RayBand (T : ℝ → ℝ) (U : PlaneRays.Profile) (ε η w A : ℝ) : Prop where
  bg : Background T U 1 univ
  position : ∀ z, Below T z → ∀ i,
    |z.2 - (timingData i).position ε - α U i z| + A + 2*η <
      2*|z.1 - (timingData i).time ε| + w/(8*ε)

private theorem speed_tolerance {C d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u : State, ‖u-rest‖ ≤ C*ε →
      ∀ i, eigenvalue i u ∈ Icc (i.c-d) (i.c+d) := by
  have hs : ∀ᶠ u in 𝓝 rest, ∀ i, eigenvalue i u ∈ Icc (i.c-d) (i.c+d) := by
    apply eventually_all.mpr
    intro i
    exact (eigenvalue_smooth i rest_oblique).continuousAt.eventually
      (Icc_mem_nhds (by rw [eigenvalue_rest]; linarith) (by rw [eigenvalue_rest]; linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hl : ∀ᶠ e in 𝓝 (0:ℝ), C*e < r :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hl] with ε he u hu
  exact hr' (show u ∈ Metric.closedBall rest r by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hu.trans he.le)

theorem ray_band (hw : 0 < w) (η A : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
      (∀ x, T x ≤ 2*leftFast.τ/ε) → RayBand T U ε η w A := by
  let L := 2*leftFast.τ
  have hL : 0 < L := mul_pos two_pos leftFast.τ_pos
  let d := w / 16 / L
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,_,_,_,C,_,he⟩ := estimates 0 (p := 3) (A := 18) (τ := 73) (δ := 1/2)
    (by decide) hL.le (by norm_num) le_rfl (by norm_num [Entry.radius]) (by norm_num)
  have small : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, (|(timingData i).ξ| + A + 2*η)*e < w/16 := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using (show 0 < w/16 by positivity))
  filter_upwards [he,speed_tolerance (C := C) hd,eventually_nhdsWithin_of_eventually_nhds small]
    with ε hregular hs hc T U reg hT
  have h := hregular T U reg hT
  refine ⟨h.background_of_subset (subset_univ K),?_⟩
  intro z hz i
  have hb : z.2 - α U i z ∈ Icc ((i.c-d)*z.1) ((i.c+d)*z.1) :=
    (h.bg.velocity i).band hz (fun p hp => hs _ (h.state p hp) i)
  have h₁ : |z.2 - α U i z - i.c*z.1| ≤ d*z.1 :=
    abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have h₂ : d*z.1 ≤ w/16/ε := by
    calc
      _ ≤ d*(L/ε) := mul_le_mul_of_nonneg_left (hz.2.le.trans (hT _)) hd.le
      _ = _ := by rw [← mul_div_assoc,show d*L = w/16 from div_mul_cancel₀ _ hL.ne']
  have h₃ : |(timingData i).ξ| + A + 2*η < w/16/ε := (lt_div_iff₀ h.pos).mpr (hc i)
  have h₄ : |i.c*(z.1 - (timingData i).time ε)| ≤ 2*|z.1 - (timingData i).time ε| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [Wall.rest_bound i]) (abs_nonneg _)
  have eq : z.2 - (timingData i).position ε - α U i z =
      z.2 - α U i z - i.c*z.1 + i.c*(z.1 - (timingData i).time ε) + - (timingData i).ξ := by
    rw [Localization.Profile.position,timingData_c]
    ring
  rw [eq]
  have ha := abs_add_le (z.2 - α U i z - i.c*z.1) (i.c*(z.1 - (timingData i).time ε))
  have hh := abs_add_le (z.2 - α U i z - i.c*z.1 + i.c*(z.1 - (timingData i).time ε))
    (- (timingData i).ξ)
  rw [abs_neg] at hh
  rw [show w/(8*ε) = 2*(w/16/ε) by ring]
  linarith only [ha,hh,h₁,h₂,h₃,h₄]

/-- An attained label comes with its complete regular trajectory and the
local characteristic equation, not just a formal value of X. -/
structure Attained (T : ℝ → ℝ) (U : PlaneRays.Profile) (i : Family) (t a : ℝ) : Prop where
  below : Below T (t,X U i (t,a))
  inverse : α U i (t,X U i (t,a)) = a
  travel : Travel (PlaneRays.speed U i) t a (X U i (t,a))
  characteristic : PlaneEquations.CharacteristicAt i U (X U i) (t,a)

theorem Attained.restrict {s : ℝ} {K : Set State}
    (ht : Attained T U i t a) (bg : Background T U 1 K) (hs : s ∈ Icc 0 t) :
    Attained T U i s a := by
  have h : Below T (s,X U i (s,α U i (t,X U i (t,a)))) ∧
      Travel (PlaneRays.speed U i) s (α U i (t,X U i (t,a)))
        (X U i (s,α U i (t,X U i (t,a)))) :=
    (bg.velocity i).on_ray ht.below hs
  rw [ht.inverse] at h
  have he : α U i (s,X U i (s,a)) = a := h.2.label_eq
  have ch : PlaneEquations.CharacteristicAt i U (X U i) (s,α U i (s,X U i (s,a))) :=
    bg.characteristic i h.1
  rw [he] at ch
  exact ⟨h.1,he,h.2,ch⟩

structure RaisedRays (ε η w A : ℝ) (i : Family) (R : ℝ → ℝ) (θ : ℝ)
    (T : ℝ → ℝ) (U : PlaneRays.Profile) : Prop where
  roof : RaisedStage ε η w i R θ T
  regular : Regular T U ε
  band : RayBand T U ε η w A

namespace RaisedRays

variable (h : RaisedRays ε η w A i R θ T U)
include h

theorem foreign (hz : Below T z) (ht : R z.2 ≤ z.1) (hne : j ≠ i) :
    A < |α U j z| := by
  have hh := h.roof.foreign_distance hne (ht.trans_lt hz.2) ht hz.2.le
  have hb := h.band.position z hz j
  have hu := abs_sub_le (z.2 - (timingData j).position ε) (α U j z) 0
  rw [sub_zero,sub_zero] at hu
  rw [← mul_comm ε 2,← div_div] at hh
  rw [← mul_comm ε 8,← div_div] at hb
  linarith only [hh,hb,hu,h.roof.width,h.roof.delay]

/-- This also excludes any principal label of the chosen family from
the transition region. -/
theorem near (hz : Below T z) (ht : |z.1 - (timingData i).time ε| ≤ η)
    (ha : |α U i z| ≤ A) : |z.2 - (timingData i).position ε| < w/(8*ε) := by
  have hu := abs_sub_le (z.2 - (timingData i).position ε) (α U i z) 0
  rw [sub_zero,sub_zero] at hu
  linarith only [hu,h.band.position z hz i,ha,ht]

theorem center (hz : Below T z) (ht : R z.2 ≤ z.1) (ha : |α U i z| ≤ A) :
    |z.2 - (timingData i).position ε| < w/(8*ε) :=
  h.near hz (h.roof.window (ht.trans_lt hz.2) ht hz.2.le).2.2.2 ha

private theorem cover (ht : t ∈ Ico ((timingData i).time ε - 2*η)
      ((timingData i).time ε - η + 2*η*θ)) (h₂ : 0 ≤ t) (ha : |a| ≤ A) :
    Attained T U i t a := by
  let c := (timingData i).position ε
  let r := w/(4*ε)
  have hr : 0 < r := by
    unfold r
    rw [← mul_comm ε 4,← div_div]
    exact div_pos h.roof.width (by norm_num)
  have h₁ : |t - (timingData i).time ε| ≤ 2*η := by
    have b := mul_le_mul_of_nonneg_left h.roof.fraction.2 (mul_pos two_pos h.roof.delay).le
    exact abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2,b,h.roof.delay]⟩
  have below (x : ℝ) (hx : x ∈ Icc (c-r) (c+r)) : Below T (t,x) := by
    have hx' : |x-c| ≤ r := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact ⟨h₂,ht.2.trans_eq (h.roof.plateau hx').symm⟩
  have b (x) (hx : x ∈ Icc (c-r) (c+r)) : |x-c-α U i (t,x)| + A < r := by
    have h₃ : |x-c-α U i (t,x)| + A + 2*η <
        2*|t - (timingData i).time ε| + w/(8*ε) := h.band.position _ (below x hx) i
    unfold r
    rw [← mul_comm ε 4,← div_div]
    rw [← mul_comm ε 8,← div_div] at h₃
    linarith only [h₃,h₁,h.roof.wide,h.roof.delay]
  have continuous : ContinuousOn (fun x => α U i (t,x)) (Icc (c-r) (c+r)) := by
    intro x hx
    exact ((h.band.bg.inverse i (below x hx)).1.continuousAt.comp (f := fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hl : c-r ≤ c+r := by linarith only [hr]
  have lower : α U i (t,c-r) ≤ a := by
    linarith only [b _ (left_mem_Icc.mpr hl),neg_le_abs (c-r-c-α U i (t,c-r)),
      (abs_le.mp ha).1]
  have upper : a ≤ α U i (t,c+r) := by
    linarith only [b _ (right_mem_Icc.mpr hl),le_abs_self (c+r-c-α U i (t,c+r)),
      (abs_le.mp ha).2]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl continuous (show a ∈
    Icc (α U i (t,c-r)) (α U i (t,c+r)) from ⟨lower,upper⟩)
  change α U i (t,x) = a at he
  have tr : Travel (PlaneRays.speed U i) t (α U i (t,x)) x :=
    (h.band.bg.velocity i).travel (below x hx)
  have ch : PlaneEquations.CharacteristicAt i U (X U i) (t,α U i (t,x)) :=
    h.band.bg.characteristic i (below x hx)
  rw [he] at tr ch
  have ex : X U i (t,a) = x := tr.position_eq
  have hh : Below T (t,X U i (t,a)) := ex.symm ▸ below x hx
  have hi : α U i (t,X U i (t,a)) = a := by rw [ex,he]
  exact ⟨hh,hi,by rw [ex]; exact tr,ch⟩

/-- Restricting the trajectory in the core proves attainment at all
earlier times, including for the initial graph at θ = 0. -/
theorem forward (ht : t ∈ Ico 0 ((timingData i).time ε - η + 2*η*θ)) (ha : |a| ≤ A) :
    Attained T U i t a := by
  let s := max t ((timingData i).time ε - 2*η)
  have hs : t ≤ s := le_max_left _ _
  have hup : s < (timingData i).time ε - η + 2*η*θ := by
    apply max_lt ht.2
    linarith only [h.roof.delay,mul_nonneg (mul_pos two_pos h.roof.delay).le h.roof.fraction.1]
  exact (h.cover ⟨le_max_right _ _,hup⟩ (ht.1.trans hs) ha).restrict h.band.bg ⟨ht.1,hs⟩

/-- Every principal label reaches every horizontal time of the added
core, independently of the solution outside this graph. -/
theorem core (ht : t ∈ Ico ((timingData i).time ε - η)
      ((timingData i).time ε - η + 2*η*θ)) (ha : |a| ≤ A) :
    Attained T U i t a ∧ |X U i (t,a) - (timingData i).position ε| < w/(8*ε) := by
  let c := (timingData i).position ε
  have h₁ : |t - (timingData i).time ε| ≤ η := by
    have b := mul_le_mul_of_nonneg_left h.roof.fraction.2 (mul_pos two_pos h.roof.delay).le
    exact abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2,b]⟩
  have h₂ : 0 ≤ t := by
    have e : R c = (timingData i).time ε - η :=
      h.roof.base.1.plateau i c (by simpa [c] using h.roof.width.le)
    exact (h.roof.base.2.positive c 0).le.trans (e.trans_le ht.1)
  have he := h.forward ⟨h₂,ht.2⟩ ha
  exact ⟨he,h.near he.below h₁ (by rw [he.inverse]; exact ha)⟩

end RaisedRays

theorem raised_rays (_hη : 0 < η) (hw : 0 < w) (A : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i R θ T U, RaisedStage ε η w i R θ T →
      Regular T U ε → RaisedRays ε η w A i R θ T U := by
  filter_upwards [ray_band hw η A] with ε h i R θ T U roof reg
  exact ⟨roof,reg,h T U reg roof.top⟩

end MHDFourCusp.Regional
end
