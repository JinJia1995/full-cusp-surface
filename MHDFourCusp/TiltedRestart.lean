import MHDFourCusp.TiltedGraph

/-!
# A uniform three-dimensional MHD restart from a spacelike graph

The graph height is fixed for a single restart. Its derivative enters
the initial state of an autonomous symmetric system. A common bound
on the six spatial derivatives in the native energy gives a common
time radius, independent of the graph and the trace.

All fields below live on the Cartesian cover and have period 2π in each
transverse coordinate. The physical equations hold on both sides of
the graph. No component of the magnetic field or velocity is suppressed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set
open Cauchy.Native (ax period pos)
open Divergence (Field SolvesAt dt)
open scoped ContDiff

abbrev Datum := Space → State

def Periods (g : Datum) :=
  ∀ i : Fin 2, Function.Periodic g ((2 * Real.pi) • (Pi.single i.succ 1 : Space))

def profile (R : ℝ → ℝ) (g : Datum) (x : Space) : Aux :=
  Aug.pair (g x) (deriv R (x 0))

def input (R : ℝ → ℝ) (g : Datum) : Extended := Cartesian.lift (profile R g)

def base : Extended := fun _ => Aug.pair rest 0

abbrev Bound (K : Set State) (B : ℝ) (R : ℝ → ℝ) (g : Datum) :=
  StripNorm.SliceBound ax Cauchy.Native.volume base (box K) (input R g) 0 B

abbrev Step (J : Set Aux) (r B : ℝ) (R : ℝ → ℝ) (g : Datum) (F : Extended) :=
  Reg.RegularStep ax (Cartesian.directions trans) op Cauchy.Native.volume base J 0 r B
    (input R g) F

/-- A physical solution with a smooth periodic representative. Only
the range and the equation are restricted to a neighborhood of the graph. -/
structure Solution (K : Set State) (r : ℝ) (R : ℝ → ℝ) (g : Datum) (U : Field) : Prop where
  smooth : ContDiff ℝ ∞ U
  periods : periodic U
  trace : ∀ x : Space, U (event (R (x 0)) x) = g x
  values : ∀ z, |clock z - R (axis z)| ≤ r → U z ∈ K
  equation : ∀ z, |clock z - R (axis z)| < r → SolvesAt U z

variable {K G : Set State} {J : Set Aux} {R : ℝ → ℝ} {g : Datum}
  {F : Extended} {U : Field} {B r : ℝ} {z : Point}

theorem profile_smooth (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (profile R g) := by
  let u : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (Aug.coords (E := State) (W := ℝ)).symm.contDiff.comp
    (hg.prodMk ((contDiff_infty_iff_deriv.mp hR).2.comp u.contDiff))

theorem input_smooth (hR : ContDiff ℝ ∞ R) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (input R g) := Cartesian.lift_smooth (profile_smooth hR hg)

theorem profile_periodic (R : ℝ → ℝ) (hp : Periods g) (i : Fin 2) :
    Function.Periodic (profile R g) (period i • (Pi.single i.succ 1 : Space)) := by
  intro x
  rw [profile,profile,Cauchy.Native.period,hp i x]
  simp [Pi.single_apply]

theorem input_periodic (R : ℝ → ℝ) (hp : Periods g) (i : Fin 2) :
    Function.Periodic (input R g) (ax.period i) := by
  have h := Cartesian.lift_period (profile_periodic R hp i)
  rw [map_smul,Cartesian.spatial_single] at h
  rw [Cauchy.Native.ax,Cartesian.axes_period]
  exact h

@[simp] theorem input_event (R : ℝ → ℝ) (g : Datum) (t : ℝ) (x : Space) :
    input R g (event t x) = profile R g x := by
  have h : Cartesian.spaceProj 2 (vec .t) = 0 := by
    funext j
    simp [Cartesian.spaceProj,vec,Cartesian.e]
  simp [input,Cartesian.lift,event,h]

theorem step_values (a : Step J r B R g F) (hz : |clock z| ≤ r) : F z ∈ J := by
  have ht : Cartesian.time 2 z ∈ Icc (0-r) (0+r) := by
    simpa only [zero_sub,zero_add] using abs_le.mp hz
  obtain ⟨x,Δ,he,per,_⟩ := ax.cylinder_pair (Cartesian.axes_span zero_lt_one period pos)
    a.per a.per z
  exact (congrArg F he |>.trans (per _)).symm ▸ (a.bounded _ ht).1 x

theorem step_equation (a : Step J r B R g F) (hz : |clock z| < r) :
    Cartesian.equation op trans F z :=
  a.equation z (by simpa only [zero_sub,zero_add] using abs_lt.mp hz)

/-- The slope is transported on the vertical lines of the translated clock. -/
theorem step_frozen (a : Step J r B R g F) (hj : J ⊆ domain) (hz : |clock z| < r) :
    frozen F z = deriv R (axis z) := by
  let x := Cartesian.spaceProj 2 z
  let H := fun t => frozen F (event t x)
  have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt H 0 t := by
    have line : HasDerivAt (fun y => event y x) dt t := by
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const (vec .t)).add_const (Cartesian.spatial 2 x)
    have he : |clock (event t x)| < r := by rw [clock_event]; exact abs_lt.mpr ht
    have dh := ((equation_iff (a.smooth.differentiable (by simp) _)
      (hj (step_values a he.le))).mp (step_equation a he)).2
    have hf : ContDiff ℝ ∞ (frozen F) :=
      (Aug.passive (E := State) (W := ℝ)).contDiff.comp a.smooth
    have d : HasDerivAt H (fderiv ℝ (frozen F) (event t x) dt) t :=
      HasFDerivAt.comp_hasDerivAt (l := frozen F) (f := fun y => event y x) t
        (hf.differentiable (by simp) (event t x)).hasFDerivAt line
    rwa [dh] at d
  have hr := (abs_nonneg _).trans_lt hz
  have b := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hd t ht).deriv,norm_zero])
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)
    (show clock z ∈ Ioo (-r) r from abs_lt.mp hz)
  rw [zero_mul] at b
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  change frozen F (event (clock z) (Cartesian.spaceProj 2 z)) = frozen F (event 0 x) at eq
  rw [event_of_point] at eq
  rw [eq,frozen,Function.comp_apply,a.trace _ (clock_event _ _),input_event]
  rfl

theorem step_solution (a : Step J r B R g F) (hj : J ⊆ domain) (hR : ContDiff ℝ ∞ R) :
    Solution (Aug.physical '' J) r R g (decode R F) := by
  refine ⟨decode_smooth hR a.smooth,decode_periodic R a.per,?_,?_,?_⟩
  · intro x
    rw [decode,Function.comp_apply,shift_event,Pi.neg_apply,add_neg_cancel,extract,
      Function.comp_apply,a.trace _ (clock_event _ _),input_event]
    rfl
  · intro z hz
    refine ⟨F (shift (-R) z),step_values a ?_,rfl⟩
    rwa [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
  · intro z hz
    have ht : |clock (shift (-R) z)| < r := by
      rwa [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
    have h := decode_solves hR a.smooth (hj (step_values a ht.le))
      (step_equation a ht) (step_frozen a hj ht)
    rwa [neg_shift] at h

/-- The native step retains the six-derivative energy bound on parallel
graphs and the continuity in the displacement from the input graph. -/
theorem native (ho : IsOpen G) (hk : IsCompact K) (safe : Safe K) (sub : K ⊆ G)
    (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set Aux, IsCompact J ∧ J ⊆ tube G ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ (R : ℝ → ℝ) (g : Datum), ContDiff ℝ ∞ R → ContDiff ℝ ∞ g → Periods g →
      Bound K B R g → ∃ F, Step J r T R g F := by
  letI : MeasurableSpace Aux := borel Aux
  letI : BorelSpace Aux := ⟨rfl⟩
  obtain ⟨r,hr,J,hj,hs,T,ht,h⟩ := LocalConstruction.native_regular_step
    zero_lt_one period pos op trans form symmetric (tube_open ho) inter_subset_left
    (box_compact hk) (box_sub safe sub) (fun _ => Aug.pair rest 0)
    contDiff_const ⟨0,fun _ _ _ => rfl⟩ B hB
  exact ⟨r,hr,J,hj,hs,T,ht,fun R g hR hg hp hb =>
    h 0 (input R g) (input_smooth hR hg) (input_periodic R hp) hb⟩

/-- The compact range and radius are chosen before the graph and the
three-dimensional trace. The native input bound includes the slope. -/
theorem uniform (ho : IsOpen G) (hk : IsCompact K) (safe : Safe K) (sub : K ⊆ G)
    (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set State, IsCompact J ∧ J ⊆ G ∧
      ∀ (R : ℝ → ℝ) (g : Datum), ContDiff ℝ ∞ R → ContDiff ℝ ∞ g → Periods g →
      Bound K B R g → ∃ U, Solution J r R g U := by
  obtain ⟨r,hr,J,hj,hs,_,_,solve⟩ := native ho hk safe sub hB
  refine ⟨r,hr,Aug.physical '' J,hj.image Aug.physical.continuous,
    image_subset_iff.mpr (fun _ ht => (hs ht).2),?_⟩
  intro R g hR hg hp hb
  obtain ⟨F,hF⟩ := solve R g hR hg hp hb
  exact ⟨decode R F,step_solution hF (hs.trans inter_subset_left) hR⟩

end MHDFourCusp.MHD.GraphStep
