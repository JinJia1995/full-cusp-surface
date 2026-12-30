import MHDFourCusp.EntranceCellBending

/-!
# Signs at the pressure faces

The curvature lies between half and twice the reference curvature
on every fibre of the cell. The longitudinal minimum lies in the
middle half of the cell. These facts also give a quantitative
outward slope at both label faces.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.Linearized (timingData)
open PressureWord.Hierarchy (EndSigns)
variable {A B : ℝ} {b₀ : Box}

structure Thin (i : Family) (ρ δ L ε : ℝ) : Prop where
  bend : ε * Terminal.Reading.curvPrice i ρ L ≤ (timingData i).curvature/4
  ridge : Leading.width i L ρ * ε ≤ δ/2

theorem thin (i : Family) (ρ L : ℝ) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Thin i ρ δ L ε := by
  apply eventually_nhdsWithin_of_eventually_nhds
  have ha : ∀ᶠ ε in 𝓝 (0:ℝ),
      ε*Terminal.Reading.curvPrice i ρ L < (timingData i).curvature/4 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using div_pos (timingData i).curvature_pos (by norm_num : (0:ℝ)<4))
  have hb : ∀ᶠ ε in 𝓝 (0:ℝ), Leading.width i L ρ * ε < δ/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos hd)
  exact (ha.and hb).mono fun _ hv => ⟨hv.1.le,hv.2.le⟩

theorem same_slope (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) :
    PressureWord.Hierarchy.slope (chart u w ρ) (event s l y) =
      Terminal.Reading.first (actualChart u w ρ t) (event s l y) :=
  DFunLike.congr_fun ((spacing_germ (u := u) t hs hl y).fderiv_eq (𝕜 := ℝ)) db

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t)
  (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hc : Thin i ρ δ L ε) (hd : 0 < δ) (hw : δ ≤ ρ/4)
  (hp : StrongCompression i τ ρ L A B u (actualChart u w ρ t))

include h g hg hc hw

theorem slope_grows (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    StrictMonoOn (fun l =>
      PressureWord.Hierarchy.slope (chart u w ρ) (event s l y) -
      (timingData i).curvature/4*l) (Icc (-δ) δ) := by
  let f := actualChart u w ρ t
  have hv (l) (hl : l ∈ Icc (-δ) δ) : |l| < ρ/2 :=
    inner_label g.size.1 (abs_le.mp ((abs_le.mpr hl).trans hw))
  have he (l) (hl : l ∈ Icc (-δ) δ) :
      HasDerivAt (fun v => Terminal.Reading.first f (event s v y) -
        (timingData i).curvature/4*v)
        (Terminal.Reading.second f (event s l y) - (timingData i).curvature/4) l := by
    have hu := Terminal.Reading.along (Terminal.Reading.smooth_first
      (g.at_level hs (hv l hl) y).2.2.1)
    simpa only [mul_one] using hu.sub ((hasDerivAt_id' l).const_mul ((timingData i).curvature/4))
  have hm : StrictMonoOn (fun l => Terminal.Reading.first f (event s l y) -
      (timingData i).curvature/4*l) (Icc (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun l hl => (he l hl).continuousAt.continuousWithinAt) ?_
    intro l hl'
    have hl := interior_subset hl'
    have h₁ := (Terminal.Reading.convex h g hg hs (hv l hl) y hc.bend).1
    rw [Terminal.Reading.same_curvature hs (hv l hl) y t] at h₁
    rw [(he l hl).deriv]
    unfold f
    linarith only [h₁,(timingData i).curvature_pos]
  intro a ha b hb hab
  dsimp only
  rw [same_slope hs (hv a ha) y t,same_slope hs (hv b hb) y t]
  exact hm ha hb hab

include hd hp

theorem faces (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let f := chart u w ρ
    PressureWord.Hierarchy.slope f (event s (-δ) y) ≤ -δ*(timingData i).curvature/8 ∧
      δ*(timingData i).curvature/8 ≤ PressureWord.Hierarchy.slope f (event s δ y) := by
  let v := actualChart u w ρ t
  let m := ridge v ρ (event s 0 y)
  have hmax := hp.maximum s hs y
  have h₀ : (0:ℝ) ∈ Tube.Labels (ρ/4) :=
    abs_le.mp (by rw [abs_zero]; exact (div_pos g.size.1 (by norm_num)).le)
  have hm : |m| ≤ δ/2 := (h.near_axis g hg hs (inner_label g.size.1 hmax.1.1) y
    (hmax.1.2 _ h₀)).1.trans hc.ridge
  have hs' : PressureWord.Hierarchy.slope (chart u w ρ) (event s m y) = 0 :=
    (same_slope hs (inner_label g.size.1 hmax.1.1) y t).trans hmax.2.2.2.1
  have hm' := abs_le.mp hm
  have hm'' := abs_le.mp (hm.trans (half_le_self hd.le))
  have hu := slope_grows h g hg hc hw hs y
  have hh : -δ ≤ δ := by linarith only [hd]
  have hl := hu (left_mem_Icc.mpr hh) hm'' (by linarith only [hd,hm'.1])
  have hr := hu hm'' (right_mem_Icc.mpr hh) (by linarith only [hd,hm'.2])
  dsimp only at hl hr ⊢
  rw [hs'] at hl hr
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hm'.1 (timingData i).curvature_pos.le]
  linarith only [hr,mul_le_mul_of_nonneg_right hm'.2 (timingData i).curvature_pos.le]

theorem ends (fit : Fits ε (τ i) δ b₀) :
    EndSigns b₀ (chart u w ρ) (2*(timingData i).curvature) ∧
    b₀.On (fun z => (timingData i).curvature/2 ≤ PressureWord.Hierarchy.curvature
      (chart u w ρ) z) := by
  have ht (s) (hs : s ∈ Icc b₀.start b₀.stop) : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [fit.start,hs.1,h.time.short],hs.2.trans_lt fit.stop⟩
  have hc' : b₀.On (fun z => PressureWord.Hierarchy.curvature (chart u w ρ) z ∈
      Icc ((timingData i).curvature/2) (2*(timingData i).curvature)) := by
    intro s hs z hz
    rw [space_event]
    exact Terminal.Reading.convex h g hg (ht s hs)
      (inner_label g.size.1 (abs_le.mp ((fit.labels hz).trans hw))) _ hc.bend
  have ha := (timingData i).curvature_pos
  refine ⟨⟨by positivity,fun s hs z hz => (hc' s hs z hz).2,?_,?_⟩,
    fun s hs z hz => (hc' s hs z hz).1⟩
  · intro s hs z _ hl
    rw [space_event,hl,fit.left,CartesianEnergy.bottom_zero]
    exact (faces h g hg hc hd hw hp (ht s hs) _).1.trans (by
      linarith only [mul_pos hd ha])
  intro s hs z _ hl
  rw [space_event,hl,fit.right,CartesianEnergy.top_zero]
  exact (show 0 ≤ δ*(timingData i).curvature/8 by positivity).trans
    (faces h g hg hc hd hw hp (ht s hs) _).2


end MHDFourCusp.Terminal.EntranceCell
end
