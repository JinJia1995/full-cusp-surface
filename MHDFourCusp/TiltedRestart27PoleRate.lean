import MHDFourCusp.TiltedRestart27ClockAxes
import MHDFourCusp.TiltedRestart27SliceLimit

/-!
# Time scale at the minimizer of the limiting pressure spacing

A time secant is evaluated at a fixed label on each interval. Its
left and right bounds have the same limit even when the minimizing
label as a function of time is only known to have a limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open Tube (Labels Slice Minimizes)
open PressureWord.Top.Joint.Fiber.Roof (open_slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (readSpacing)

variable {δ r τ ε c C a : ℝ} {z : Angles} {F : X → Q} {G : X → X →L[ℝ] Q}
    {m : ℝ → ℝ}

theorem open_inner (hr : 0 < r) {t v : ℝ}
    (time : t ∈ Ioo (τ-δ) τ) (label : v ∈ Labels (r/2)) :
    closedStrip (-r) r δ ∈ 𝓝 ((t-τ,z,v) : X) := by
  have interior : ((t-τ,z,v) : X) ∈ openStrip (-r) r δ :=
    ⟨⟨by change -δ < t - τ; linarith only [time.1],sub_neg.mpr time.2⟩,half_radius hr label⟩
  exact mem_of_superset ((isOpen_Ioo.prod (open_slab _ _)).mem_nhds interior)
    (open_sub_closed _ _ _)

theorem review_left (hr : 0 < r) (hδ : 0 < δ) (_a' : a ∈ Labels (r/2))
    (m' : Tendsto m (𝓝[<] τ) (𝓝 a))
    (stay : ∀ t ∈ Ioo (τ-δ) τ, m t ∈ Labels (r/2)) :
    Tendsto (fun t => ((t-τ,z,m t) : X)) (𝓝[<] τ)
      (𝓝[closedStrip (-r) r δ] ((0,z,a) : X)) := by
  have up : Tendsto (fun t => t-τ) (𝓝[<] τ) (𝓝 0) := by
    simpa only [sub_self] using
      ((show Tendsto id (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds).sub_const τ)
  refine tendsto_nhdsWithin_iff.mpr ⟨up.prodMk_nhds (tendsto_const_nhds.prodMk_nhds m'),?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self τ hδ)] with t ht
  exact mem_of_mem_nhds (open_inner hr ht (stay t ht))

theorem spacing_secant (hr : 0 < r) (hδ : 0 < δ) (a' : a ∈ Labels (r/2))
    (m' : Tendsto m (𝓝[<] τ) (𝓝 a))
    (stay : ∀ t ∈ Ioo (τ-δ) τ, m t ∈ Labels (r/2))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContinuousOn G (closedStrip (-r) r δ))
    (axis : ∀ y ∈ closedStrip (-r) r δ, fderivWithin ℝ F (closedStrip (-r) r δ) y et = G y et) :
    let J := fun t v => (F (t-τ,z,v)).2.1.1
    Tendsto (fun t => (J t (m t)-J τ (m t))/(τ-t)) (𝓝[<] τ)
      (𝓝 (-(G (0,z,a) et).2.1.1)) := by
  intro J
  let W := closedStrip (-r) r δ
  have live : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (τ-δ) τ := Ioo_mem_nhdsLT (sub_lt_self τ hδ)
  have mean (t) (ht : t ∈ Ioo (τ-δ) τ) :
      ∃ s ∈ Ioo t τ, (G (s-τ,z,m t) et).2.1.1 = (J τ (m t)-J t (m t))/(τ-t) := by
    let p := fun s => ((s-τ,z,m t) : X)
    have path (s) : HasDerivAt p et s :=
      ((hasDerivAt_id' s).sub_const τ).prodMk (hasDerivAt_const s (z,m t))
    have wrap : MapsTo p (Icc t τ) W :=
      fun s hs => ⟨⟨by change -δ < s-τ; linarith only [ht.1,hs.1],sub_nonpos.mpr hs.2⟩,
        half_radius hr (stay t ht)⟩
    have cont : ContinuousOn (fun s => J s (m t)) (Icc t τ) :=
      (sf.continuousOn.comp (fun s _ => (path s).continuousAt.continuousWithinAt) wrap).snd.fst.fst
    refine exists_hasDerivAt_eq_slope (fun s => J s (m t))
      (fun s => (G (p s) et).2.1.1) ht.2 cont ?_
    intro s hs
    have mem := wrap (Ioo_subset_Icc_self hs)
    have op : W ∈ 𝓝 (p s) := open_inner hr ⟨ht.1.trans hs.1,hs.2⟩ (stay t ht)
    have read := axis _ mem
    rw [fderivWithin_of_mem_nhds op] at read
    have fd := ((sf _ mem).contDiffAt op).differentiableAt (by decide)
    have deriv := (readSpacing.hasFDerivAt.comp _ fd.hasFDerivAt).comp_hasDerivAt s (path s)
    rw [ContinuousLinearMap.comp_apply,read] at deriv
    exact deriv
  choose! s hs using mean
  have clock : Tendsto s (𝓝[<] τ) (𝓝 τ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto id (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds) tendsto_const_nhds
      (live.mono fun t ht => (hs t ht).1.1.le)
      (live.mono fun t ht => (hs t ht).1.2.le)
  have reduced : Tendsto (fun t => s t-τ) (𝓝[<] τ) (𝓝 0) := by
    simpa only [sub_self] using clock.sub_const τ
  have reach : Tendsto (fun t => ((s t-τ,z,m t) : X)) (𝓝[<] τ)
      (𝓝[W] ((0,z,a) : X)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨reduced.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds m'),?_⟩
    filter_upwards [live] with t ht
    have mid := (hs t ht).1
    exact mem_of_mem_nhds (open_inner hr ⟨ht.1.trans mid.1,mid.2⟩ (stay t ht))
  have top : ((0,z,a) : X) ∈ W := ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,half_radius hr a'⟩
  have vel := ((sg _ top).tendsto.comp reach).eval_const et
  refine vel.snd_nhds.fst_nhds.fst_nhds.neg.congr' ?_
  filter_upwards [live] with t ht
  change -(G (s t-τ,z,m t) et).2.1.1 = _
  rw [(hs t ht).2,← neg_div,neg_sub]

theorem limiting_pole_rate (hr : 0 < r) (hδ : 0 < δ)
    (m' : Tendsto m (𝓝[<] τ) (𝓝 a))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContinuousOn G (closedStrip (-r) r δ))
    (axis : ∀ y ∈ closedStrip (-r) r δ, fderivWithin ℝ F (closedStrip (-r) r δ) y et = G y et) :
    let J := fun t v => (F (t-τ,z,v)).2.1.1
    (∀ t ∈ Ioo (τ-δ) τ, Slice (J t) (r/2) c C (ε*(τ-t)) a ∧ Minimizes (J t) (r/2) (m t)) →
    J τ a = 0 ∧ (∀ v ∈ Labels (r/2), c*(v-a)^2 ≤ J τ v ∧ J τ v ≤ C*(v-a)^2) ∧
      Tendsto (fun t => J t (m t)/(τ-t)) (𝓝[<] τ) (𝓝 (-(G (0,z,a) et).2.1.1)) := by
  intro J slices
  have live : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (τ-δ) τ := Ioo_mem_nhdsLT (sub_lt_self τ hδ)
  obtain ⟨t,ht⟩ := live.exists
  have start := (slices t ht).1
  have ha := start.reference
  have end_bounds (v) (hv : v ∈ Labels (r/2)) :
      c*(v-a)^2 ≤ J τ v ∧ J τ v ≤ C*(v-a)^2 := by
    have path := review_left (z := z) hr hδ hv (m := fun _ => v)
      (τ := τ) tendsto_const_nhds (fun _ _ => hv)
    have mem : ((0,z,v) : X) ∈ closedStrip (-r) r δ :=
      ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,half_radius hr hv⟩
    have limit : Tendsto (fun s => J s v) (𝓝[<] τ) (𝓝 (J τ v)) := by
      have l := (sf.continuousOn _ mem).tendsto.comp path
      change Tendsto _ _ (𝓝 ((F (τ-τ,z,v)).2.1.1))
      rw [sub_self]
      exact l.snd_nhds.fst_nhds.fst_nhds
    have val : Tendsto (fun s => ε*(τ-s)+(v-a)^2) (𝓝[<] τ) (𝓝 ((v-a)^2)) := by
      simpa only [sub_self,mul_zero,zero_add] using
        ((((show Tendsto id (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds).const_sub τ).const_mul ε).add_const
          ((v-a)^2))
    exact ⟨le_of_tendsto_of_tendsto (val.const_mul c) limit
      (live.mono fun s hs => ((slices s hs).1.bounds v hv).1),
      le_of_tendsto_of_tendsto limit (val.const_mul C)
      (live.mono fun s hs => ((slices s hs).1.bounds v hv).2)⟩
  have zero : J τ a = 0 := by
    have pin := end_bounds a ha
    simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero] at pin
    exact le_antisymm pin.2 pin.1
  have low := spacing_secant (z := z) hr hδ ha m'
    (fun s hs => (slices s hs).2.1) sf sg axis
  have high := spacing_secant (z := z) hr hδ ha (m := fun _ => a) (τ := τ)
    tendsto_const_nhds (fun _ _ => ha) sf sg axis
  refine ⟨zero,end_bounds,tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_⟩
  · filter_upwards [live] with s hs
    have nn := (mul_nonneg start.lo.le (sq_nonneg _)).trans
      (end_bounds _ (slices s hs).2.1).1
    exact div_le_div_of_nonneg_right (sub_le_self _ nn) (sub_nonneg.mpr hs.2.le)
  · filter_upwards [live] with s hs
    change J s (m s)/(τ-s) ≤ (J s a-J τ a)/(τ-s)
    rw [zero,sub_zero]
    exact div_le_div_of_nonneg_right ((slices s hs).2.2 a ha) (sub_nonneg.mpr hs.2.le)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.spacing_secant
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.limiting_pole_rate
