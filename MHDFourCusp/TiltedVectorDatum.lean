import MHDFourCusp.TiltedVectorGraph
import MHDFourCusp.Rest
import CartesianMeasure
import SmoothResult

/-! Finite-energy slice data for the localized graph restart. The bound
is an input for local existence and is verified separately. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set Filter MeasureTheory Topology
open Divergence (Point Field dt dx SolvesAt)
open scoped ContDiff Topology

private def twoPi (_ : Fin 2) : ℝ := 2 * Real.pi
private theorem period_pos (i : Fin 2) : 0 < twoPi i :=
  mul_pos (by norm_num) Real.pi_pos

abbrev datumAx := Cartesian.axes zero_lt_one twoPi period_pos
abbrev datumVolume := Cartesian.cylinderVolume zero_lt_one twoPi period_pos

abbrev Datum := Space → State

def Periods (g : Datum) :=
  ∀ i : Fin 2, Function.Periodic g ((2 * Real.pi) • (Pi.single i.succ 1 : Space))

def profile (R : Space → ℝ) (g : Datum) (x : Space) : Aux :=
  Aug.pair (g x) (embedSlope (grad R x))

def input (R : Space → ℝ) (g : Datum) : Extended := Cartesian.lift (profile R g)

def base : Extended := fun _ => Aug.pair rest 0

abbrev Bound (K : Set State) (B : ℝ) (R : Space → ℝ) (g : Datum) :=
  StripNorm.SliceBound datumAx datumVolume base (box K) (input R g) 0 B

variable {K : Set State} {R : Space → ℝ} {g : Datum}

theorem profile_smooth (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (profile R g) :=
  (Aug.coords (E := State) (W := SlopeState)).symm.contDiff.comp (hg.prodMk (embedSlope.contDiff.comp (grad_smooth hR)))

theorem input_smooth (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (input R g) := Cartesian.lift_smooth (profile_smooth hR hg)

theorem profile_periodic (R : Space → ℝ) (hR : HeightPeriods R)
    (hp : Periods g) (i : Fin 2) :
    Function.Periodic (profile R g) (twoPi i • (Pi.single i.succ 1 : Space)) := by
  have p := hR i
  let v := (2*Real.pi) • (Pi.single i.succ 1 : Space)
  have hder (x : Space) : fderiv ℝ R (x+v) = fderiv ℝ R x := by
    rw [← fderiv_comp_add_right v, funext p]
  intro x
  rw [profile,profile,twoPi,hp i x]
  change Aug.pair (g x) (embedSlope (grad R (x+v))) = Aug.pair (g x) (embedSlope (grad R x))
  have he : grad R (x+v) = grad R x := by
    funext j
    unfold grad
    rw [hder x]
  rw [he]

theorem input_periodic (R : Space → ℝ) (hR : HeightPeriods R) (hp : Periods g) (i : Fin 2) :
    Function.Periodic (input R g) (datumAx.period i) := by
  have h := Cartesian.lift_period (profile_periodic R hR hp i)
  rw [map_smul,Cartesian.spatial_single] at h
  rw [datumAx,Cartesian.axes_period]
  exact h

@[simp] theorem input_event (R : Space → ℝ) (g : Datum) (t : ℝ) (x : Space) :
    input R g (event t x) = profile R g x := by
  have h : Cartesian.spaceProj 2 dt = 0 := by
    funext j
    simp [Cartesian.spaceProj,dt,Cartesian.e]
  simp [input,Cartesian.lift,event,h]

/-- A normal-compact augmented profile gives a finite native restart budget.
The tail condition is on the whole augmented profile, including the slope. -/
theorem compact_input_bound (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g)
    (L₀ : ℝ)
    (htail : ∀ z : Point, L₀ < |Cartesian.longitudinal 2 z| → input R g z = base z)
    (hstate : ∀ x : Space, g x ∈ K)
    (hslope : ∀ x : Space, slopeSize (grad R x) ≤ 9/16) :
    ∃ B : ℝ, 0 ≤ B ∧ Bound K B R g := by
  let N := 2 * Cusp.Weights.sob (2+1) + 1
  let ρ := fun z => Cusp.Entry.spatialDensity Cartesian.e none N (input R g) base (datumAx.cylinder 0 z)
  let S := Set.Icc (-L₀) L₀ ×ˢ (Set.univ : Set (Set.Icc (Cartesian.lower 1)
      (Cartesian.upper 1 twoPi)))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hcont : Continuous ρ := by
    have hc : Continuous (datumAx.cylinder 0) :=
      datumAx.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
    apply continuous_finset_sum
    intro α _
    have h₁ := Cusp.Embedding.mixed_smooth Cartesian.e α (input_smooth hR hg)
    have h₂ := Cusp.Embedding.mixed_smooth Cartesian.e α
      (show ContDiff ℝ ∞ base from contDiff_const)
    exact ((h₁.continuous.comp hc).sub (h₂.continuous.comp hc)).norm.pow 2
  have hzero : ∀ z ∉ S, ρ z = 0 := by
    intro z hz
    have hout : L₀ < |Cartesian.longitudinal 2 (datumAx.cylinder 0 z)| := by
      rw [(datumAx.cylinder_coord 0 z).2]
      exact lt_of_not_ge (fun h => hz ⟨abs_le.mp h,mem_univ _⟩)
    have hEq : input R g =ᶠ[𝓝 (datumAx.cylinder 0 z)] base := by
      filter_upwards [(isOpen_lt continuous_const
        (Cartesian.longitudinal 2).continuous.abs).eventually_mem hout] with w hw
      exact htail w hw
    apply Finset.sum_eq_zero
    intro α _
    rw [(Cusp.Germ.mixed_eventuallyEq Cartesian.e α hEq).eq_of_nhds,sub_self,norm_zero]
    norm_num
  have hI : MeasureTheory.Integrable ρ datumVolume :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hS hzero)
  let E := ∫ z, ρ z ∂datumVolume
  refine ⟨E,MeasureTheory.integral_nonneg (fun z => Cusp.Entry.spatialDensity_nonneg ..),?_,hI,le_rfl⟩
  intro z
  change Aug.pair (g (Cartesian.spaceProj 2 (datumAx.cylinder 0 z)))
    (embedSlope (grad R (Cartesian.spaceProj 2 (datumAx.cylinder 0 z)))) ∈ box K
  exact ⟨by simpa only [Aug.physical_pair] using hstate _,by simpa only [Aug.passive_pair,tilt_embed] using hslope _⟩

/-- The common radius for late cuts requires a common bound, not a separate
budget for each cut. A fixed normal slab and a uniform pointwise density bound
give one input budget. -/
theorem uniform_compact_input_bound {L C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : Space → ℝ) (g : Datum),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ g →
      (∀ z : Point, L < |Cartesian.longitudinal 2 z| → input R g z = base z) →
      (∀ x : Space, g x ∈ K) →
      (∀ x : Space, slopeSize (grad R x) ≤ 9/16) →
      (∀ z, Cusp.Entry.spatialDensity Cartesian.e none
        (2 * Cusp.Weights.sob (2+1) + 1) (input R g) base (datumAx.cylinder 0 z) ≤ C) →
      Bound K B R g := by
  let μ := datumVolume
  let S : Set (ℝ × Set.Icc (Cartesian.lower 1) (Cartesian.upper 1 twoPi)) :=
    Prod.fst ⁻¹' Icc (-L) L
  have hS : MeasurableSet S := measurable_fst measurableSet_Icc
  have hCompact : IsCompact S := by
    rw [show S = Icc (-L) L ×ˢ Set.univ by
      ext z
      simp [S]]
    exact isCompact_Icc.prod isCompact_univ
  have mfin : μ S < (⊤ : ENNReal) := hCompact.measure_lt_top
  let b := S.indicator (fun _ => C)
  have hb : Integrable b μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const.mpr (Or.inr mfin))
  have hb₀ : ∀ z, 0 ≤ b z := fun z => by
    by_cases hz : z ∈ S <;> simp [b,hz,hC]
  refine ⟨∫ z, b z ∂μ, integral_nonneg hb₀, ?_⟩
  intro R g hR hg htail hstate hslope hden
  obtain ⟨_,_,h⟩ := compact_input_bound hR hg L htail hstate hslope
  refine ⟨h.1,h.2.1,integral_mono h.2.1 hb ?_⟩
  intro z
  by_cases hz : z ∈ S
  · rw [show b z = C from indicator_of_mem hz _]
    exact hden z
  · have hout : L < |Cartesian.longitudinal 2 (datumAx.cylinder 0 z)| := by
      rw [(datumAx.cylinder_coord 0 z).2]
      exact lt_of_not_ge (fun h => hz (abs_le.mp h))
    have he : input R g =ᶠ[𝓝 (datumAx.cylinder 0 z)] base := by
      filter_upwards [(isOpen_lt continuous_const
        (Cartesian.longitudinal 2).continuous.abs).eventually_mem hout] with y hy
      exact htail y hy
    have hzero : Entry.spatialDensity Cartesian.e none (2 * Cusp.Weights.sob (2+1) + 1)
        (input R g) base (datumAx.cylinder 0 z) = 0 := by
      apply Finset.sum_eq_zero
      intro α _
      rw [(Germ.mixed_eventuallyEq Cartesian.e α he).eq_of_nhds,sub_self,norm_zero]
      norm_num
    exact hzero.le.trans (hb₀ z)

/-- For a localized graph the augmented tail is exactly the rest pair,
provided the physical datum itself equals rest on that tail. -/
theorem localized_input_tail (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) (L : ℝ)
    (hχ : ∀ y, L < |y| → χ y = 0)
    (hg : ∀ x : Space, L < |x 0| → g x = rest)
    {z : Point} (hz : L < |Cartesian.longitudinal 2 z|) :
    input (TiltedCutoff.localized a χ h) g z = base z := by
  let x := Cartesian.spaceProj 2 z
  have hx : L < |x 0| := hz
  have h0 : grad (TiltedCutoff.localized a χ h) x = 0 := by
    funext j
    exact TiltedCutoff.grad_outside a χ h L hχ hx j
  change Aug.pair (g x) (embedSlope (grad (TiltedCutoff.localized a χ h) x)) = Aug.pair rest 0
  rw [hg x hx,h0,map_zero]

/-- A physical solution with a smooth periodic representative. Only
the range and the equation are restricted to a neighborhood of the graph. -/
structure Solution (K : Set State) (r : ℝ) (R : Space → ℝ) (g : Datum) (U : Field) : Prop where
  smooth : ContDiff ℝ ∞ U
  periods : ∀ i : Fin 2, Function.Periodic U ((2*Real.pi) • dx i.succ)
  trace : ∀ x : Space, U (event (R x) x) = g x
  values : ∀ z, |clock z - R (Cartesian.spaceProj 2 z)| ≤ r → U z ∈ K
  equation : ∀ z, |clock z - R (Cartesian.spaceProj 2 z)| < r → SolvesAt U z

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.compact_input_bound
#print axioms MHDFourCusp.MHD.GraphVector.uniform_compact_input_bound
