import MHDFourCusp.Linearized
import MHDFourCusp.PlaneEquations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The two crossing integrals for the first compression times

Section 3, equation `ip:coeff`. The transverse products in the amplitude
equation vanish after time two. The diagonal contribution to the spacing
has constant slope. All the other contributions to the spacing can be
integrated exactly by evaluating the incoming projection at the endpoints.
-/

noncomputable section
namespace MHDFourCusp.MHD.Linearized

open Set MeasureTheory Filter
open PlaneEquations (pair speedDerivative)
open scoped Topology ContDiff Interval

def overlap (i j k : Family) (a s : ℝ) : ℝ :=
  wave j (ray i a s) * wave k (ray i a s)

def amplitudeSource (i : Family) (a s : ℝ) : ℝ :=
  ∑ j, ∑ k with j < k, pair i rest j k * overlap i j k a s

def spacingSource (i : Family) (a s : ℝ) : ℝ :=
  ∑ j, speedDerivative i rest j * wave j (ray i a s)

/-- The initial correction caused by varying the eigenrow. -/
def initialShift (i : Family) (a : ℝ) : ℝ :=
  fderiv ℝ (magnetosonicRow i) rest (profile a) (deriv profile a)

/-- The order-two coefficient of the weighted wave after the crossings. -/
def V₂ (i : Family) (a : ℝ) : ℝ :=
  initialShift i a +
    ∑ j, ∑ k with j < k, pair i rest j k * ∫ s in Ioi (0:ℝ), overlap i j k a s

/-- The order-one displacement of the spacing. -/
def B (i : Family) (a : ℝ) : ℝ :=
  -∑ j ∈ Finset.univ.erase i, speedDerivative i rest j / (i.c - j.c) * projected j a

/-- The order-two coefficient of the subsequent spacing derivative. -/
def Q (i : Family) (a : ℝ) : ℝ :=
  genuine i rest * V₂ i a +
    fderiv ℝ (genuine i) rest (column i rest) * projected i a * deriv (projected i) a

theorem overlap_eq (i j k : Family) (a s : ℝ) :
    overlap i j k a s = deriv (projected j) (a + (i.c - j.c) * s) *
        deriv (projected k) (a + (i.c - k.c) * s) := by
  rw [overlap, wave_ray, wave_ray]

theorem ray_continuous (i : Family) (a : ℝ) : Continuous (ray i a) :=
  continuous_id.prodMk (continuous_const.add (continuous_const.mul continuous_id))

theorem overlap_continuous (i j k : Family) (a : ℝ) : Continuous (overlap i j k a) :=
  ((wave_smooth j).continuous.comp (ray_continuous i a)).mul
    ((wave_smooth k).continuous.comp (ray_continuous i a))

theorem amplitudeSource_continuous (i : Family) (a : ℝ) :
    Continuous (amplitudeSource i a) := by
  exact continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
    continuous_const.mul (overlap_continuous i j k a)

theorem spacingSource_continuous (i : Family) (a : ℝ) :
    Continuous (spacingSource i a) := by
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((wave_smooth j).continuous.comp (ray_continuous i a))

theorem overlap_zero (i : Family) {j k : Family} (hjk : j ≠ k) (a : ℝ)
    {s : ℝ} (hs : 2 ≤ s) : overlap i j k a s = 0 :=
  pair_zero hjk (z := ray i a s) hs

theorem overlap_integrable (i : Family) {j k : Family} (hjk : j ≠ k) (a : ℝ) :
    IntegrableOn (overlap i j k a) (Ioi 0) := by
  have ht : IntegrableOn (overlap i j k a) (Icc 0 2) :=
    (overlap_continuous i j k a).continuousOn.integrableOn_Icc
  refine (ht.union (integrableOn_zero (s := Ioi 2) (μ := volume) (E := ℝ) |>.congr_fun
    (g := overlap i j k a) ?_ measurableSet_Ioi)).mono_set ?_
  · intro s hs
    exact (overlap_zero i hjk a (le_of_lt hs)).symm
  · intro s hs
    exact (le_or_gt s 2).imp (fun e => ⟨le_of_lt hs, e⟩) id

theorem overlap_integral (i : Family) {j k : Family} (hjk : j ≠ k) (a : ℝ)
    {T : ℝ} (hT : 2 ≤ T) :
    (∫ s in (0:ℝ)..T, overlap i j k a s) = ∫ s in Ioi (0:ℝ), overlap i j k a s := by
  rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ T)]
  symm
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  rintro s ⟨hs, hs'⟩
  exact overlap_zero i hjk a (hT.trans (le_of_not_ge fun h => hs' ⟨hs,h⟩))

/-- The integral to infinity is attained on every fixed interval of length
at least two, uniformly in the label. -/
theorem amplitude_integral (i : Family) (a : ℝ) {T : ℝ} (hT : 2 ≤ T) :
    initialShift i a + (∫ s in (0:ℝ)..T, amplitudeSource i a s) = V₂ i a := by
  have hc (j k : Family) : Continuous (fun s => pair i rest j k * overlap i j k a s) :=
    continuous_const.mul (overlap_continuous i j k a)
  unfold V₂ amplitudeSource
  congr 1
  rw [intervalIntegral.integral_finset_sum
    (fun j _ => (continuous_finset_sum _ (fun k _ => hc j k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun k _ => (hc j k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul, overlap_integral i (Finset.mem_filter.mp hk).2.ne a hT]

theorem integrated_projection {i j : Family} (hij : i ≠ j) (a T : ℝ) :
    (∫ s in (0:ℝ)..T, wave j (ray i a s)) =
      (projected j (a + (i.c - j.c) * T) - projected j a) / (i.c - j.c) := by
  have hd (s : ℝ) : HasDerivAt (fun r => projected j (a + (i.c - j.c) * r))
      ((i.c - j.c) * wave j (ray i a s)) s := by
    have hc := (((projected_smooth j).differentiable (by simp)
      (a + (i.c - j.c) * s)).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul (i.c - j.c)).const_add a))
    rw [wave_ray, mul_comm (i.c - j.c) (deriv (projected j) _)]
    simpa only [mul_one] using hc
  have hc := (wave_smooth j).continuous.comp (ray_continuous i a)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun s _ => hd s) ((hc.intervalIntegrable _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul, mul_zero, add_zero] at he
  rw [eq_div_iff (sub_ne_zero.mpr (Family.c_injective.ne hij)), mul_comm]
  exact he

theorem spacing_integral (i : Family) (a : ℝ) {T : ℝ} (hT : |a| + 1 ≤ T) :
    (∫ s in (0:ℝ)..T, spacingSource i a s) = T * compression rest profile i a + B i a := by
  have hc (j : Family) : Continuous (fun s => speedDerivative i rest j * wave j (ray i a s)) :=
    continuous_const.mul ((wave_smooth j).continuous.comp (ray_continuous i a))
  unfold spacingSource B
  rw [intervalIntegral.integral_finset_sum (fun j _ => (hc j).intervalIntegrable _ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have he : (fun s => wave i (ray i a s)) = fun _ => deriv (projected i) a := by
      ext s; simp [wave_ray]
    rw [intervalIntegral.integral_const_mul, he, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    change _ = T * (speedDerivative i rest i * deriv (projected i) a)
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1.symm
    have hz := projected_zero j (far_label hij hT)
    rw [label_ray] at hz
    rw [intervalIntegral.integral_const_mul, integrated_projection hij, hz]
    ring

/-- The second variation can reach at most nine label units from the
origin. Before time two a label moves by at most eight units in any other
family, and after that time the first-order modes no longer meet. -/
theorem V₂_zero (i : Family) {a : ℝ} (ha : 9 ≤ |a|) : V₂ i a = 0 := by
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 2) (j : Family) : wave j (ray i a s) = 0 := by
    rw [wave_ray]
    apply slope_zero
    have hi : |i.c| ≤ 2 := frame.bounded i
    have hj : |j.c| ≤ 2 := frame.bounded j
    have h₁ : |i.c - j.c| ≤ 4 := by linarith [abs_sub i.c j.c]
    have h₂ : |(i.c - j.c) * s| ≤ 8 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.1,hs.2]
    have h₃ := abs_sub (a + (i.c - j.c) * s) ((i.c - j.c) * s)
    rw [add_sub_cancel_right] at h₃
    linarith
  have he : (∫ s in (0:ℝ)..2, amplitudeSource i a s) = 0 := by
    have h : EqOn (amplitudeSource i a) (fun _ => 0) (uIcc (0:ℝ) 2) := by
      rw [uIcc_of_le (by norm_num)]
      intro s hs
      simp [amplitudeSource, overlap, hv s hs]
    rw [intervalIntegral.integral_congr h]
    simp
  rw [← amplitude_integral i a (le_refl 2), he]
  simp [initialShift, profile_outside (show 1 ≤ |a| by linarith)]

theorem later_label {i j : Family} (h : i ≠ j) {a s : ℝ} (hs : |a| + 9 ≤ s) :
    9 ≤ |label j (ray i a s)| := by
  have hp : 0 ≤ s := by linarith [abs_nonneg a]
  have hg := mul_le_mul_of_nonneg_right (speed_gap h) hp
  have he : (i.c - j.c) * s = label j (ray i a s) - a := by rw [label_ray]; ring
  rw [← abs_of_nonneg hp] at hg
  rw [← abs_mul, he, abs_of_nonneg hp] at hg
  linarith [abs_sub (label j (ray i a s)) a]

/-! ## Differentiating the actual transport equations

Write the physical state as `rest + ε • F`. The scaled equation has a
regular value at zero amplitude. The weighted wave divided by the amplitude
is then regular as well. One derivative in the amplitude recovers its
quadratic physical coefficient.
-/
namespace Scaled
open PlaneBlock Interaction
open PlaneEquations (Point Field Scalar CharacteristicAt)

def physical (ε : ℝ) (u : State) : State := rest + ε • u
def row (ε : ℝ) (i : Family) (u : State) : Row := magnetosonicRow i (physical ε u)
def mode (ε : ℝ) (F : Field) (i : Family) : Scalar := component (row ε i) F (0, 1)

/-- The evolution equation for the perturbation after cancelling the common
factor `ε`. Its value at `ε = 0` is the frozen linear operator. -/
structure At (ε : ℝ) (F : Field) (z : Point) : Prop where
  smooth : ContDiffAt ℝ 2 F z
  admissible : physical ε (F z) ∈ oblique
  coplanar : ∀ᶠ y in 𝓝 z, F y ∈ tangent
  pde : ∀ᶠ y in 𝓝 z, fderiv ℝ F y (1, 0) =
    -longitudinal (physical ε (F y)) (fderiv ℝ F y (0, 1))

variable {F : Field} {X : Scalar} {ε : ℝ} {z q : Point} {i : Family}

theorem physical_deriv (ε : ℝ) (u : State) :
    HasFDerivAt (physical ε) (ε • ContinuousLinearMap.id ℝ State) u :=
  ((hasFDerivAt_id _).const_smul ε).const_add rest

theorem At.diff (h : At ε F z) : DifferentiableAt ℝ F z :=
  h.smooth.differentiableAt (by decide)

theorem mode_scale (h : DifferentiableAt ℝ F z) (ε : ℝ) (i : Family) :
    PlaneEquations.wave (physical ε ∘ F) i z = ε * mode ε F i z := by
  unfold PlaneEquations.wave mode component row
  rw [((physical_deriv ε (F z)).comp z h.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  rfl

private theorem plane (ε : ℝ) {u : State} (hu : u ∈ tangent) : Plane 1 (physical ε u) := by
  obtain ⟨hb, hs, hv, hm⟩ := hu
  simp [Plane, physical, PiLp.add_apply, PiLp.smul_apply, hb, hs, hv, hm]

theorem At.decomposition (h : At ε F z) :
    fderiv ℝ F z (0, 1) = ∑ j, mode ε F j z • column j (physical ε (F z)) := by
  have ht := derivative_tangent (U := fun y => rest + F y)
    (h.diff.const_add _) (b := 1) (h.coplanar.mono fun y hy => by
      simpa only [physical, one_smul] using plane 1 hy) (0,1)
  rw [fderiv_const_add] at ht
  exact decompose h.admissible (plane ε h.coplanar.self_of_nhds).2.2.2 ht

/-- The scaled field gives a solution in the original physical variables. -/
theorem At.unscaled (h : At ε F z) : PlaneEquations.SolutionAt 1 (physical ε ∘ F) z := by
  have hc : ContDiffAt ℝ 2 (physical ε ∘ F) z :=
    contDiffAt_const.add (contDiffAt_const.smul h.smooth)
  refine ⟨hc, h.admissible, h.coplanar.mono fun y hy => plane ε hy, ?_⟩
  filter_upwards [h.pde, h.coplanar.eventually_nhds, h.smooth.eventually (by decide)]
    with y he hv hy
  have hd := (physical_deriv ε (F y)).comp y (hy.differentiableAt (by decide)).hasFDerivAt
  have hm := derivative_tangent hd.differentiableAt (b := 1)
    (hv.mono fun w hw => plane ε hw)
  apply (reduced_iff (plane ε hv.self_of_nhds) (hm (1,0)) (hm (0,1))).mp
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, he, map_smul]
  simp

theorem At.row_diff (h : At ε F z) (i : Family) :
    DifferentiableAt ℝ (row ε i) (F z) :=
  ((magnetosonicRow_smooth i h.admissible).differentiableAt
    (by simp)).comp (F z) (physical_deriv ε (F z)).differentiableAt

theorem At.row_derivative (h : At ε F z) (i : Family) (v : State) :
    fderiv ℝ (row ε i) (F z) v =
      ε • fderiv ℝ (magnetosonicRow i) (physical ε (F z)) v := by
  have hc := ((magnetosonicRow_smooth i h.admissible).differentiableAt
    (by simp)).hasFDerivAt.comp (F z) (physical_deriv ε (F z))
  change fderiv ℝ (magnetosonicRow i ∘ physical ε) (F z) v = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

theorem At.conservation (h : At ε F z) (i : Family) :
    fderiv ℝ (mode ε F i) z (1,0) +
      fderiv ℝ (fun y => eigenvalue i (physical ε (F y)) * mode ε F i y) z (0,1) =
    ε * ∑ j, ∑ k with j < k, pair i (physical ε (F z)) j k *
      (mode ε F j z * mode ε F k z) := by
  have hopen : ∀ᶠ y in 𝓝 z, physical ε (F y) ∈ oblique :=
    ((physical_deriv ε (F z)).continuousAt.comp h.diff.continuousAt)
      (oblique_open.mem_nhds h.admissible)
  have hor := conservation_pairs (C := longitudinal ∘ physical ε)
    (s := eigenvalue i ∘ physical ε) h.smooth (h.row_diff i) h.pde
    (hopen.mono fun _ hy => magnetosonicRow_eigen i hy)
    (fun j => column j (physical ε (F z))) (fun j => eigenvalue j (physical ε (F z)))
    (fun j => mode ε F j z) h.decomposition (fun j => column_eigen j h.admissible)
  refine hor.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [exterior_apply, PlaneEquations.pair_apply, h.row_derivative, h.row_derivative,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

def weighted (ε : ℝ) (F : Field) (X : Scalar) (i : Family) (q : Point) : ℝ :=
  spacing X q * mode ε F i (graph X q)

theorem At.weighted_eq (h : At ε F (graph X q))
    (hx : CharacteristicAt i (physical ε ∘ F) X q) :
    fderiv ℝ (weighted ε F X i) q (1,0) =
      ε * (spacing X q * ∑ j, ∑ k with j < k, pair i (physical ε (F (graph X q))) j k *
        (mode ε F j (graph X q) * mode ε F k (graph X q))) := by
  have hb : DifferentiableAt ℝ (eigenvalue i ∘ physical ε ∘ F) (graph X q) :=
    ((eigenvalue_smooth i h.admissible).differentiableAt (by simp)).comp (graph X q)
          ((physical_deriv ε _).differentiableAt.comp (graph X q) h.diff)
  have hw := component_differentiable h.smooth (h.row_diff i) (0,1)
  refine (weighted_transport hx.smooth hb hw hx.flow).trans ?_
  unfold mode
  have hc := h.conservation i
  simpa only [Function.comp_def, mode, hc, mul_left_comm] using
    congrArg (fun u => spacing X q * u) hc

theorem At.spacing_eq (h : At ε F (graph X q))
    (hx : CharacteristicAt i (physical ε ∘ F) X q) :
    fderiv ℝ (spacing X) q (1,0) =
      ε * (spacing X q * ∑ j, speedDerivative i (physical ε (F (graph X q))) j *
        mode ε F j (graph X q)) := by
  have hs := ((eigenvalue_smooth i h.admissible).differentiableAt (by simp)).hasFDerivAt
  have hb := (hs.comp _ (physical_deriv ε _)).comp _ h.diff.hasFDerivAt
  rw [spacing_derivative hx.smooth hb.differentiableAt hx.flow, hb.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, h.decomposition,
    map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, speedDerivative, mul_comm, mul_left_comm, mul_assoc]

/-- The fixed regular slab assumption refers only to the equations, the
corresponding characteristic flow, their regularity and the initial data.
In particular no coefficient at the final time is prescribed. -/
structure Slab (U : ℝ → Field) (Y : ℝ → Scalar) (i : Family) (T : ℝ) : Prop where
  field : ∀ z : Point, z.1 ∈ Ico 0 T → ContDiffAt ℝ 3 (Function.uncurry U) (0, z)
  chart : ∀ q : Point, q.1 ∈ Ico 0 T → ContDiffAt ℝ 3 (Function.uncurry Y) (0, q)
  initial : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a, U ε (0, a) = profile a ∧ Y ε (0, a) = a
  system : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z : Point, z.1 ∈ Ioo 0 T →
    At ε (U ε) z ∧ CharacteristicAt i (physical ε ∘ U ε) (Y ε) z

/-- The traces below have arguments `(ε,t)` at fixed initial label `a`. -/
def J (Y : ℝ → Scalar) (a : ℝ) (w : Point) : ℝ := spacing (Y w.1) (w.2, a)
def position (Y : ℝ → Scalar) (a : ℝ) (w : Point) : Point := graph (Y w.1) (w.2, a)
def stateAt (U : ℝ → Field) (Y : ℝ → Scalar) (a : ℝ) (w : Point) : State :=
  physical w.1 (U w.1 (position Y a w))
def W (U : ℝ → Field) (Y : ℝ → Scalar) (a : ℝ) (j : Family) (w : Point) : ℝ :=
  mode w.1 (U w.1) j (position Y a w)
def V (U : ℝ → Field) (Y : ℝ → Scalar) (a : ℝ) (i : Family) (w : Point) : ℝ :=
  weighted w.1 (U w.1) (Y w.1) i (w.2, a)

private theorem partial_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → Point → E} {y : ℝ × Point}
    (h : ContDiffAt ℝ 3 (Function.uncurry A) y) :
    ContDiffAt ℝ 2 (fun w : ℝ × Point => fderiv ℝ (A w.1) w.2 (0, 1)) y := by
  have hc : ContDiffAt ℝ 2
      (fun w => fderiv ℝ (Function.uncurry A) w (0, (0,1))) y :=
    (h.fderiv_right (by decide)).clm_apply contDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually (by decide)] with w hw
  have hd := (hw.differentiableAt (by decide)).hasFDerivAt.comp (f := fun z => (w.1,z)) w.2
    ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2))
  exact DFunLike.congr_fun hd.fderiv (0,1)

variable {U : ℝ → Field} {Y : ℝ → Scalar} {T s a : ℝ}

namespace Slab

theorem frozen (h : Slab U Y i T) : Solution (U 0) T where
  initial x := (h.initial.self_of_nhds x).1
  continuous z hz := ((h.field z hz).continuousAt.comp
    (f := fun z => (0, z)) (continuousAt_const.prodMk (continuousAt_id' z))).continuousWithinAt
  regular z hz := (h.system.self_of_nhds z hz).1.diff
  equation z hz := by
    have he := (h.system.self_of_nhds z hz).1.pde.self_of_nhds
    rw [he]
    simp [physical]

theorem zero_position (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    Y 0 (s, a) = a + i.c * s := by
  have hi := (h.initial.self_of_nhds a).2
  rcases hs.1.eq_or_lt with e | pos
  · rw [← e, hi, mul_zero, add_zero]
  have hc : ContinuousOn (fun t => Y 0 (t, a)) (Icc 0 s) := by
    intro t ht
    exact ((h.chart (t,a) ⟨ht.1, ht.2.trans_lt hs.2⟩).continuousAt.comp
      (f := fun t => (0, (t, a)))
      (continuousAt_const.prodMk ((continuousAt_id' t).prodMk continuousAt_const))).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt (fun r => Y 0 (r,a)) i.c t := by
    have hx := (h.system.self_of_nhds (t,a) ⟨ht.1, ht.2.trans hs.2⟩).2
    have hh := hx.diff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))
    rw [hx.flow.self_of_nhds] at hh
    simpa only [Function.comp_def, physical, zero_smul, add_zero, eigenvalue_rest] using hh
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => i.c) pos hc hd
  rw [hi, sub_zero, eq_div_iff pos.ne'] at he
  linarith

theorem zero_J (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) : J Y a (0,s) = 1 := by
  have hd := (h.chart (s,a) hs).differentiableAt (by decide)
  have hy : DifferentiableAt ℝ (Y 0) (s,a) :=
    hd.comp (s,a) (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_id')
  have h₁ := hy.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a s).prodMk (hasDerivAt_id' a))
  have h₂ := ((hasDerivAt_id' a).add_const (i.c * s)).congr_of_eventuallyEq
    (f₁ := fun b => Y 0 (s,b)) (Eventually.of_forall (h.zero_position hs))
  exact h₁.unique h₂

theorem zero_W (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (a : ℝ) (j : Family) :
    W U Y a j (0,s) = wave j (ray i a s) := by
  have he : U 0 =ᶠ[𝓝 (ray i a s)] state := by
    have hx : (ray i a s).1 ∈ Ioo 0 T := hs
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds hx.1 hx.2)] with z hz
    exact h.frozen.unique ⟨hz.1.le,hz.2⟩ z.2
  have hr : position Y a (0,s) = ray i a s :=
    Prod.ext rfl (h.zero_position ⟨hs.1.le, hs.2⟩ a)
  unfold W mode component row wave
  rw [hr, he.fderiv_eq (𝕜 := ℝ)]
  simp [physical]

theorem J_regular (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    ContDiffAt ℝ 2 (J Y a) (0, s) :=
  (partial_regular (h.chart (s,a) hs)).comp (0,s)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

theorem position_regular (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    ContDiffAt ℝ 3 (position Y a) (0, s) :=
  contDiffAt_snd.prodMk ((h.chart (s,a) hs).comp (0,s)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))

theorem state_regular (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    ContDiffAt ℝ 3 (stateAt U Y a) (0, s) := by
  have hg := contDiffAt_fst.prodMk (h.position_regular hs a)
  have hu := (h.field (position Y a (0,s)) hs).comp (0,s) hg
  exact contDiffAt_const.add (contDiffAt_fst.smul hu)

theorem W_regular (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) (j : Family) :
    ContDiffAt ℝ 2 (W U Y a j) (0, s) := by
  have ho : stateAt U Y a (0,s) ∈ oblique := by simpa [stateAt, physical] using rest_oblique
  have hr := ((magnetosonicRow_smooth j ho).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
    (0,s) ((h.state_regular hs a).of_le (by decide))
  have hg := contDiffAt_fst.prodMk (h.position_regular hs a)
  have hd := (partial_regular (h.field (position Y a (0,s)) hs)).comp (0,s) (hg.of_le (by decide))
  exact hr.clm_apply hd

theorem V_regular (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    ContDiffAt ℝ 2 (V U Y a i) (0, s) :=
  (h.J_regular hs a).mul (h.W_regular hs a i)

/-- Right sides after factoring out the single remaining power of ε. -/
def rateJ (U : ℝ → Field) (Y : ℝ → Scalar) (a : ℝ) (i : Family) (w : Point) : ℝ :=
  J Y a w * ∑ j, speedDerivative i (stateAt U Y a w) j * W U Y a j w

def rateV (U : ℝ → Field) (Y : ℝ → Scalar) (a : ℝ) (i : Family) (w : Point) : ℝ :=
  J Y a w * ∑ j, ∑ k with j < k, pair i (stateAt U Y a w) j k *
    (W U Y a j w * W U Y a k w)

theorem rates_diff (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (a : ℝ) :
    DifferentiableAt ℝ (rateJ U Y a i) (0,s) ∧
    DifferentiableAt ℝ (rateV U Y a i) (0,s) := by
  have ho : stateAt U Y a (0,s) ∈ oblique := by simpa [stateAt, physical] using rest_oblique
  have hu := (h.state_regular hs a).differentiableAt (by decide)
  have hj := (h.J_regular hs a).differentiableAt (by decide)
  have hw (j : Family) := (h.W_regular hs a j).differentiableAt (by decide)
  constructor
  · refine hj.mul (DifferentiableAt.sum fun j _ => ?_)
    exact (((PlaneEquations.speedDerivative_smooth i j ho).differentiableAt
      (by simp)).comp (0,s) hu).mul (hw j)
  · refine hj.mul (DifferentiableAt.sum fun j _ => DifferentiableAt.sum fun k _ => ?_)
    exact (((PlaneEquations.pair_smooth i j k ho).differentiableAt
      (by simp)).comp (0,s) hu).mul ((hw j).mul (hw k))

theorem rates_zero (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (a : ℝ) :
    rateJ U Y a i (0,s) = spacingSource i a s ∧
    rateV U Y a i (0,s) = amplitudeSource i a s := by
  have hu : stateAt U Y a (0,s) = rest := by simp [stateAt, physical]
  simp only [rateJ, rateV, spacingSource, amplitudeSource, overlap,
    h.zero_J ⟨hs.1.le,hs.2⟩ a, hu, one_mul, h.zero_W hs, and_self]

private theorem along_time {G : ℝ → Scalar} {r : Scalar}
    (hc : ContDiffAt ℝ 2 (fun w : Point => G w.1 (w.2,a)) (0,s))
    (h : ∀ᶠ ε in 𝓝 (0:ℝ), DifferentiableAt ℝ (G ε) (s,a) ∧
      fderiv ℝ (G ε) (s,a) (1,0) = ε * r (ε,s)) :
    ∀ᶠ ε in 𝓝 (0:ℝ),
      fderiv ℝ (fun w : Point => G w.1 (w.2,a)) (ε,s) (0,1) = ε * r (ε,s) := by
  have hε := (continuousAt_id' (0:ℝ)).prodMk (continuousAt_const (y := s))
  filter_upwards [h, hε.tendsto.eventually (hc.eventually (by decide))] with ε he h'
  have d₁ := (h'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s ε).prodMk (hasDerivAt_id' s))
  have d₂ := he.1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s a))
  exact (d₁.unique d₂).trans he.2

theorem transport (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (a : ℝ) :
    (∀ᶠ ε in 𝓝 (0:ℝ), fderiv ℝ (J Y a) (ε,s) (0,1) = ε * rateJ U Y a i (ε,s)) ∧
    (∀ᶠ ε in 𝓝 (0:ℝ), fderiv ℝ (V U Y a i) (ε,s) (0,1) = ε * rateV U Y a i (ε,s)) := by
  have hs' : s ∈ Ico 0 T := ⟨hs.1.le,hs.2⟩
  constructor
  · apply along_time (G := fun ε => spacing (Y ε)) (h.J_regular hs' a)
    filter_upwards [h.system] with ε he
    have hx := (he (s,a) hs).2
    have hu := (he (graph (Y ε) (s,a)) hs).1
    exact ⟨spacing_differentiable hx.smooth, hu.spacing_eq hx⟩
  · apply along_time (G := fun ε => weighted ε (U ε) (Y ε) i) (h.V_regular hs' a)
    filter_upwards [h.system] with ε he
    have hx := (he (s,a) hs).2
    have hu := (he (graph (Y ε) (s,a)) hs).1
    have hw := component_differentiable hu.smooth (hu.row_diff i) (0,1)
    exact ⟨(spacing_differentiable hx.smooth).mul
      (hw.comp (s,a) (graph_hasFDerivAt hx.diff).differentiableAt), hu.weighted_eq hx⟩

/-- Differentiate the equation `f_t = ε r` at zero amplitude, then
interchange time and amplitude derivatives. -/
private theorem vary {f r : Scalar} (hf : ContDiffAt ℝ 2 f (0,s))
    (hr : DifferentiableAt ℝ r (0,s))
    (h : ∀ᶠ ε in 𝓝 (0:ℝ), fderiv ℝ f (ε,s) (0,1) = ε * r (ε,s)) :
    HasDerivAt (fun t => fderiv ℝ f (0,t) (1,0)) (r (0,s)) s := by
  have h₂ := (hf.fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have hpartial (v w : Point) :
      fderiv ℝ (fun q => fderiv ℝ f q v) (0,s) w =
        fderiv ℝ (fderiv ℝ f) (0,s) w v := by
    simpa using DFunLike.congr_fun
      (h₂.hasFDerivAt.clm_apply (hasFDerivAt_const v (0,s))).fderiv w
  have h₁ := (h₂.clm_apply (differentiableAt_const ((0,1) : Point))).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ s))
  have hε := hr.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ s))
  have he := h₁.unique (((hasDerivAt_id' (0:ℝ)).mul hε).congr_of_eventuallyEq h)
  have ht := (h₂.clm_apply (differentiableAt_const ((1,0) : Point))).hasFDerivAt.comp_hasDerivAt
    s ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' s))
  rw [hpartial, one_mul, zero_mul, add_zero] at he
  rw [hpartial, hf.isSymmSndFDerivAt (by simp) (0,1) (1,0), he] at ht
  exact ht

theorem coefficient_odes (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (a : ℝ) :
    HasDerivAt (fun t => fderiv ℝ (J Y a) (0,t) (1,0)) (spacingSource i a s) s ∧
    HasDerivAt (fun t => fderiv ℝ (V U Y a i) (0,t) (1,0)) (amplitudeSource i a s) s := by
  have hs' : s ∈ Ico 0 T := ⟨hs.1.le,hs.2⟩
  obtain ⟨hj, hv⟩ := h.rates_diff hs' a
  obtain ⟨tj, tv⟩ := h.transport hs a
  obtain ⟨ej, ev⟩ := h.rates_zero hs a
  rw [← ej, ← ev]
  exact ⟨vary (h.J_regular hs' a) hj tj, vary (h.V_regular hs' a) hv tv⟩

private theorem slice_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → Point → E} (h : ContDiffAt ℝ 3 (Function.uncurry A) (0, z)) :
    ∀ᶠ ε in 𝓝 (0:ℝ), DifferentiableAt ℝ (A ε) z := by
  have hc := (continuousAt_id' (0:ℝ)).prodMk (continuousAt_const (y := z))
  filter_upwards [hc.tendsto.eventually (h.eventually (by decide))] with ε he
  exact (he.differentiableAt (by decide)).comp z
    ((differentiableAt_const ε).prodMk differentiableAt_id')

theorem initial_traces (h : Slab U Y i T) (hT : 0 < T) (a : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), J Y a (ε,0) = 1 ∧
      V U Y a i (ε,0) = magnetosonicRow i (data ε a) (deriv profile a) := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  filter_upwards [h.initial, slice_regular (h.field (0,a) h₀),
    slice_regular (h.chart (0,a) h₀)] with ε he hu hx
  have hl := (hasDerivAt_const a (0:ℝ)).prodMk (hasDerivAt_id' a)
  have hj : J Y a (ε,0) = 1 :=
    (hx.hasFDerivAt.comp_hasDerivAt a hl).unique ((hasDerivAt_id' a).congr_of_eventuallyEq
      (Eventually.of_forall fun b => (he b).2))
  have hd : fderiv ℝ (U ε) (0,a) (0,1) = deriv profile a :=
    (hu.hasFDerivAt.comp_hasDerivAt a hl).unique
      (((profile_smooth.differentiable (by simp)) a).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun b => (he b).1))
  have hg : graph (Y ε) (0,a) = (0,a) := Prod.ext rfl (he a).2
  refine ⟨hj, ?_⟩
  change J Y a (ε,0) * mode ε (U ε) i (graph (Y ε) (0,a)) = _
  rw [hj, one_mul, hg, mode, component, row, hd, (he a).1]
  rfl

theorem initial_coefficients (h : Slab U Y i T) (hT : 0 < T) (a : ℝ) :
    fderiv ℝ (J Y a) (0,0) (1,0) = 0 ∧
      fderiv ℝ (V U Y a i) (0,0) (1,0) = initialShift i a := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hl := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ))
  have hj := ((h.J_regular h₀ a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => (ε, (0 : ℝ)))
    (0:ℝ) hl
  have hv := ((h.V_regular h₀ a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => (ε, (0 : ℝ)))
    (0:ℝ) hl
  have hi := h.initial_traces hT a
  refine ⟨hj.unique ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq
    (hi.mono fun _ hx => hx.1)), ?_⟩
  have hd : HasDerivAt (fun ε => data ε a) (profile a) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (profile a)).const_add rest)
  have ho : data 0 a ∈ oblique := by simpa [data] using rest_oblique
  have hr := ((magnetosonicRow_smooth i ho).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hd
  have hh := hr.clm_apply (hasDerivAt_const (0:ℝ) (deriv profile a))
  have he := hv.unique (hh.congr_of_eventuallyEq (hi.mono fun _ hx => hx.2))
  simpa only [initialShift, data, zero_smul, add_zero, map_zero] using he

private theorem coefficient_continuous {f : Scalar} {t : ℝ} (ht : t < T)
    (hc : ∀ s ∈ Ico 0 T, ContDiffAt ℝ 2 f (0,s)) :
    ContinuousOn (fun s => fderiv ℝ f (0,s) (1,0)) (Icc 0 t) := by
  intro s hs
  have hd := ((hc s ⟨hs.1,hs.2.trans_lt ht⟩).fderiv_right
    (m := 1) (by decide)).clm_apply (contDiffAt_const (c := ((1,0) : Point)))
  exact (hd.continuousAt.comp (f := fun s => (0,s))
    (continuousAt_const.prodMk (continuousAt_id' s))).continuousWithinAt

/-- Both finite-time coefficients are obtained from a single solution
family on the original Cauchy slab. -/
theorem integrated_coefficients (h : Slab U Y i T) {t : ℝ} (ht : t ∈ Ico 0 T) (a : ℝ) :
    fderiv ℝ (J Y a) (0,t) (1,0) = (∫ s in (0:ℝ)..t, spacingSource i a s) ∧
    fderiv ℝ (V U Y a i) (0,t) (1,0) =
      initialShift i a + (∫ s in (0:ℝ)..t, amplitudeSource i a s) := by
  have h₁ := coefficient_continuous ht.2 (fun _ hs => h.J_regular hs a)
  have h₂ := coefficient_continuous ht.2 (fun _ hs => h.V_regular hs a)
  have hi := h.initial_coefficients (ht.1.trans_lt ht.2) a
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 h₁
    (fun u hu => (h.coefficient_odes ⟨hu.1,hu.2.trans ht.2⟩ a).1)
    ((spacingSource_continuous i a).intervalIntegrable 0 t)
  have hV := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 h₂
    (fun u hu => (h.coefficient_odes ⟨hu.1,hu.2.trans ht.2⟩ a).2)
    ((amplitudeSource_continuous i a).intervalIntegrable 0 t)
  rw [hJ, hV, hi.1, hi.2, sub_zero, add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- Equation `ip:coeff` at the end of the crossing interval. The scaling
of `V` removes one power of ε. Thus the second derivative calculation for
the physical amplitude uses just one amplitude derivative of `V`. -/
theorem entry_coefficients (h : Slab U Y i T) {t : ℝ} (ht : t < T)
    (hc : 2 ≤ t) (ha : |a| + 1 ≤ t) :
    HasDerivAt (fun ε => J Y a (ε,t)) (t * compression rest profile i a + B i a) 0 ∧
    HasDerivAt (fun ε => V U Y a i (ε,t)) (V₂ i a) 0 := by
  have hs : t ∈ Ico 0 T := ⟨by linarith, ht⟩
  have he := h.integrated_coefficients hs a
  rw [spacing_integral i a ha, amplitude_integral i a hc] at he
  have hl := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ t)
  rw [← he.1, ← he.2]
  exact ⟨((h.J_regular hs a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => (ε,t))
    (0:ℝ) hl, ((h.V_regular hs a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => (ε,t))
    (0:ℝ) hl⟩

theorem state_coefficient (h : Slab U Y i T) (hs : s ∈ Ico 0 T) (ha : |a| + 1 ≤ s) :
    HasDerivAt (fun ε => stateAt U Y a (ε,s)) (projected i a • column i rest) 0 := by
  have hg := contDiffAt_fst.prodMk (h.position_regular hs a)
  have hu := (h.field (position Y a (0,s)) hs).comp (0,s) hg
  have hl := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ s)
  have hv := (hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun ε : ℝ => (ε,s)) 0 hl
  have hd := ((hasDerivAt_id' (0:ℝ)).smul hv).const_add rest
  have he : U 0 (position Y a (0,s)) = projected i a • column i rest := by
    rw [show position Y a (0,s) = ray i a s from Prod.ext rfl (h.zero_position hs a)]
    exact (h.frozen.unique hs _).trans (separated_state i ha)
  rw [← he]
  simp only [zero_smul, one_smul, zero_add] at hd
  exact hd

private theorem zero_V (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (a : ℝ) :
    V U Y a i (0,s) = deriv (projected i) a := by
  change J Y a (0,s) * W U Y a i (0,s) = _
  rw [h.zero_J ⟨hs.1.le,hs.2⟩ a, h.zero_W hs, wave_ray]
  simp

/-- Uniform first-order Taylor estimate in amplitude on a compact set of
parameters. We apply the mean value estimate twice on the same interval.
The bound on the second differential follows from compactness. -/
theorem quadratic {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {K : Set A} (hK : IsCompact K)
    {f : ℝ × A → E} {d : A → E}
    (hf : ∀ a ∈ K, ContDiffAt ℝ 2 f (0,a))
    (hd : ∀ a ∈ K, HasDerivAt (fun ε => f (ε,a)) (d a) 0) :
    ∃ C > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ K,
      ‖f (ε,a) - (f (0,a) + ε • d a)‖ ≤ C * ε^2 := by
  let R := {x | ContDiffAt ℝ 2 f x}
  have ho : IsOpen R := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 f x from hx).eventually (by decide)
  have hi : {(0:ℝ)} ×ˢ K ⊆ R := by
    rintro ⟨x,a⟩ ⟨hx,ha⟩
    change x = 0 at hx
    exact hx.symm ▸ hf a ha
  obtain ⟨u,v,hu,_,hu₀,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hK ho hi
  obtain ⟨r,hr,hsub⟩ := (nhds_basis_Ioo_pos (0:ℝ)).mem_iff.mp
    (hu.mem_nhds (hu₀ (mem_singleton _)))
  let L := Icc (0:ℝ) (r/2) ×ˢ K
  have hs : ∀ x ∈ L, ContDiffAt ℝ 2 f x := by
    intro x hx
    exact huv ⟨hsub ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hv hx.2⟩
  let D := fun x => fderiv ℝ f x (1,0)
  let D₂ := fun x => fderiv ℝ D x (1,0)
  have hs' : ∀ x ∈ L, ContDiffAt ℝ 1 D x := fun x hx =>
    ((hs x hx).fderiv_right (by decide)).clm_apply contDiffAt_const
  have hc : ContinuousOn D₂ L := by
    intro x hx
    exact (((hs' x hx).fderiv_right (m := 0) (by decide)).clm_apply
      (contDiffAt_const (c := ((1:ℝ),(0:A))))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, ?_⟩
  have hp : 0 < r/2 := by linarith
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with ε hε hx
  intro a ha
  have he : 0 ≤ ε := le_of_lt hε
  have hm (x) (h : x ∈ Icc 0 ε) : (x,a) ∈ L := ⟨⟨h.1,h.2.trans hx.le⟩,ha⟩
  have h₁ (x) (h : x ∈ Icc 0 ε) : HasDerivAt (fun y => f (y,a)) (D (x,a)) x :=
    ((hs _ (hm x h)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ => (y,a)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))
  have h₂ (x) (h : x ∈ Icc 0 ε) : HasDerivWithinAt (fun y => D (y,a)) (D₂ (x,a)) (Icc 0 ε) x :=
    (((hs' _ (hm x h)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun y : ℝ => (y,a)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))).hasDerivWithinAt
  have h₃ (x) (h : x ∈ Ico 0 ε) : ‖D₂ (x,a)‖ ≤ |C|+1 :=
    (hC _ (hm x ⟨h.1, h.2.le⟩)).trans (by linarith [le_abs_self C])
  have h₄ (x) (h : x ∈ Ico 0 ε) : ‖D (x,a) - d a‖ ≤ (|C|+1) * ε := by
    rw [← (h₁ 0 (left_mem_Icc.mpr he)).unique (hd a ha)]
    have h' := norm_image_sub_le_of_norm_deriv_le_segment' h₂ h₃ x ⟨h.1,h.2.le⟩
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [h.2]) (by positivity))
  have h₅ (x) (h : x ∈ Icc 0 ε) : HasDerivWithinAt
      (fun y => f (y,a) - y • d a) (D (x,a) - d a) (Icc 0 ε) x := by
    simpa only [one_smul] using
      ((h₁ x h).sub ((hasDerivAt_id' x).smul_const (d a))).hasDerivWithinAt (s := Icc 0 ε)
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' h₅ h₄ ε (right_mem_Icc.mpr he)
  rw [zero_smul, sub_zero, sub_zero, sub_right_comm, sub_sub] at h'
  rwa [sq, ← mul_assoc]

/-- The derivative of a characteristic trace in an empty incoming mode
does not depend on the first-order displacement of the characteristic. -/
private theorem trace_derivative (h : Slab U Y i T) (hs : s ∈ Ioo 0 T)
    (j : Family) (hz : 1 < |label j (ray i a s)|) :
    HasDerivAt (fun ε => W U Y a j (ε,s))
      (fderiv ℝ (fun p : ℝ × Point => mode p.1 (U p.1) j p.2) (0, ray i a s) (1,0)) 0 := by
  let z := ray i a s
  let M := fun p : ℝ × Point => mode p.1 (U p.1) j p.2
  have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
  have hm : DifferentiableAt ℝ M (0,z) := by
    have hu := h.field z hs'
    have hr : ContDiffAt ℝ 3
        (fun p : ℝ × Point => physical p.1 (U p.1 p.2)) (0,z) :=
      contDiffAt_const.add (contDiffAt_fst.smul hu)
    have ho : physical 0 (U 0 z) ∈ oblique := by simpa [physical] using rest_oblique
    have hw := ((magnetosonicRow_smooth j ho).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (0,z) (hr.of_le (by decide))
    exact (hw.clm_apply (partial_regular hu)).differentiableAt (by decide)
  have h₀ : (fun y => M (0,y)) =ᶠ[𝓝 z] (fun _ => 0) := by
    have ht : z.1 ∈ Ioo 0 T := hs
    have hj : 1 < |label j z| := hz
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds ht.1 ht.2),
      (label j).continuous.continuousAt.abs.tendsto.eventually (lt_mem_nhds hj)] with y hy hyj
    have he : ray i (label i y) y.1 = y := by
      refine Prod.ext rfl ?_
      simp [ray, label_apply]
    have hp : position Y (label i y) (0,y.1) = ray i (label i y) y.1 :=
      Prod.ext rfl (h.zero_position ⟨hy.1.le,hy.2⟩ _)
    have hw := h.zero_W hy (label i y) j
    change mode 0 (U 0) j (position Y (label i y) (0,y.1)) = _ at hw
    rw [hp, he, wave_eq, slope_zero j (le_of_lt hyj)] at hw
    exact hw
  have h₁ (v : Point) : fderiv ℝ M (0,z) (0,v) = 0 := by
    have hd := hm.hasFDerivAt.comp (f := fun y => (0,y)) z
      ((hasFDerivAt_const (0:ℝ) z).prodMk (hasFDerivAt_id _))
    exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq h₀)) v
  have hg := ((h.position_regular hs' a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun ε : ℝ => (ε,s)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _))
  have hp : position Y a (0,s) = z := Prod.ext rfl (h.zero_position hs' a)
  rw [← hp] at hm
  have hc := hm.hasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => (ε,position Y a (ε,s))) 0
    ((hasDerivAt_id' _).prodMk hg)
  have he (v : Point) : fderiv ℝ M (0,position Y a (0,s)) (1,v) = fderiv ℝ M (0,z) (1,0) := by
    rw [hp, show ((1:ℝ),v) = ((1:ℝ),(0:Point)) + (0,v) by simp, map_add, h₁, add_zero]
  rw [he] at hc
  exact hc


theorem weak_coefficient {j : Family} {Z : ℝ → Scalar}
    (h : Slab U Y i T) (h' : Slab U Z j T) (hij : i ≠ j)
    (hs : s < T) (ha : |a| + 9 ≤ s) :
    HasDerivAt (fun ε => W U Y a j (ε,s)) 0 0 := by
  let b := label j (ray i a s)
  have hb : 9 ≤ |b| := later_label hij ha
  have ht : s ∈ Ioo 0 T := ⟨by linarith [abs_nonneg a],hs⟩
  have ht' : s ∈ Ico 0 T := ⟨ht.1.le,hs⟩
  have he : ray j b s = ray i a s := by
    refine Prod.ext rfl ?_
    simp [ray, b, label_apply]
  have hbj : 1 < |label j (ray j b s)| := by rw [he]; change 1 < |b|; linarith
  have h₀ : W U Z b j (0,s) = 0 := by
    rw [h'.zero_W ht, wave_eq, slope_zero j hbj.le]
  have h₁ := h'.trace_derivative ht j hbj
  have h₂ := h.trace_derivative ht j (show 1 < |b| by linarith)
  have hj : HasDerivAt (fun ε => J Z b (ε,s)) (fderiv ℝ (J Z b) (0,s) (1,0)) 0 :=
    ((h'.J_regular ht' b).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ => (ε,s)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ s))
  have hv : HasDerivAt (fun ε => V U Z b j (ε,s)) (fderiv ℝ (V U Z b j) (0,s) (1,0)) 0 :=
    ((h'.V_regular ht' b).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ => (ε,s)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ s))
  have hu := (hj.mul h₁).unique hv
  have htime : 2 ≤ s := by linarith [abs_nonneg a]
  rw [h₀, mul_zero, h'.zero_J ht' b, one_mul, zero_add, he, (h'.integrated_coefficients ht' b).2,
    amplitude_integral j b htime, V₂_zero j hb] at hu
  rw [hu] at h₂
  exact h₂


theorem rateJ_zero (h : Slab U Y i T) (hs : s ∈ Ioo 0 T) (ha : |a| + 1 ≤ s) :
    rateJ U Y a i (0,s) = compression rest profile i a := by
  rw [(h.rates_zero hs a).1, spacingSource, Finset.sum_eq_single i]
  · rw [wave_ray, sub_self, zero_mul, add_zero]
    rfl
  · intro j _ hji
    rw [other_wave_zero hji.symm ha, mul_zero]
  · simp

/-- After separation the foreign modes contribute neither to the order
one nor to the order two spacing rate. This uses all four characteristics
of a single solution, and requires no off-strip bound as an input. -/
theorem rateJ_coefficient {Z : Family → ℝ → Scalar} (h : ∀ j, Slab U (Z j) j T)
    (i : Family) (hs : s < T) (ha : |a| + 9 ≤ s) :
    HasDerivAt (fun ε => rateJ U (Z i) a i (ε,s)) (Q i a) 0 := by
  have ht : s ∈ Ioo 0 T := ⟨by linarith [abs_nonneg a],hs⟩
  have ht' : s ∈ Ico 0 T := ⟨ht.1.le,hs⟩
  have hb : |a| + 1 ≤ s := by linarith
  have hc : 2 ≤ s := by linarith [abs_nonneg a]
  have hu := (h i).state_coefficient ht' hb
  have hr : stateAt U (Z i) a (0,s) = rest := by simp [stateAt, physical]
  let f := fun j ε => speedDerivative i (stateAt U (Z i) a (ε,s)) j *
    (J (Z i) a (ε,s) * W U (Z i) a j (ε,s))
  let d := fun j => if j = i then Q i a else 0
  have hd (j) : HasDerivAt (f j) (d j) 0 := by
    have hg := ((PlaneEquations.speedDerivative_smooth i j rest_oblique).differentiableAt
      (by simp)).hasFDerivAt
    have hg' : HasDerivAt (fun ε => speedDerivative i (stateAt U (Z i) a (ε,s)) j)
        (fderiv ℝ (fun u => speedDerivative i u j) rest (projected i a • column i rest)) 0 := by
      rw [← hr] at hg
      have he := hg.comp_hasDerivAt (f := fun ε => stateAt U (Z i) a (ε,s)) _ hu
      rw [hr] at he
      exact he
    by_cases hj : j = i
    · subst j
      have h₁ := hg'.mul ((h i).entry_coefficients hs hc hb).2
      rw [hr, (h i).zero_V ht a, map_smul, smul_eq_mul, PlaneEquations.speedDerivative_self] at h₁
      change HasDerivAt (f i) (projected i a * fderiv ℝ (genuine i) rest (column i rest) *
        deriv (projected i) a + genuine i rest * V₂ i a) 0 at h₁
      simpa only [d, if_true, Q, add_comm, mul_comm (projected i a)] using h₁
    · have h₀ := (h i).weak_coefficient (h j) (Ne.symm hj) hs ha
      have hj' := ((h i).entry_coefficients hs hc hb).1
      have h₁ := hg'.mul (hj'.mul h₀)
      rw [(h i).zero_W ht a j, other_wave_zero (Ne.symm hj) hb] at h₁
      simp only [mul_zero, add_zero] at h₁
      rw [show d j = 0 from if_neg hj]
      exact h₁
  have hf : (fun ε => rateJ U (Z i) a i (ε,s)) = fun ε => ∑ j, f j ε := by
    ext ε
    rw [rateJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    ring
  rw [hf]
  have hsd : ∑ j, d j = Q i a := by simp [d]
  rw [← hsd]
  exact HasDerivAt.sum (fun j _ => hd j)


/-- A single tuple gives all four Taylor remainders one uniform constant.
The last two components are the physical quantities divided by ε. -/
def traces (U : ℝ → Field) (Y : ℝ → Scalar) (i : Family) (p : ℝ × Point) :
    State × ℝ × ℝ × ℝ :=
  (stateAt U Y p.2.2 (p.1,p.2.1), J Y p.2.2 (p.1,p.2.1),
   V U Y p.2.2 i (p.1,p.2.1), rateJ U Y p.2.2 i (p.1,p.2.1))

def traceCoefficients (i : Family) (q : Point) : State × ℝ × ℝ × ℝ :=
  (projected i q.2 • column i rest, q.1 * compression rest profile i q.2 + B i q.2,
    V₂ i q.2, Q i q.2)

theorem traces_regular (h : Slab U Y i T) (q : Point) (hs : q.1 ∈ Ico 0 T) :
    ContDiffAt ℝ 2 (traces U Y i) (0,q) ∧
    ∀ j, ContDiffAt ℝ 2 (fun p : ℝ × Point => mode p.1 (U p.1) j (graph (Y p.1) p.2)) (0,q) := by
  let G := fun p : ℝ × Point => graph (Y p.1) p.2
  let R := fun p : ℝ × Point => physical p.1 (U p.1 (G p))
  let L := fun p : ℝ × Point => spacing (Y p.1) p.2
  let M := fun j (p : ℝ × Point) => mode p.1 (U p.1) j (G p)
  have hg : ContDiffAt ℝ 3 G (0,q) := (contDiffAt_snd.fst).prodMk (h.chart q hs)
  have hl : ContDiffAt ℝ 2 L (0,q) := partial_regular (h.chart q hs)
  have hu := h.field (G (0,q)) hs
  have hp : ContDiffAt ℝ 2 (fun p => (p.1,G p)) (0,q) :=
    contDiffAt_fst.prodMk (hg.of_le (by decide))
  have huc := (hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp
    (f := fun p => (p.1,G p)) (0,q) hp
  have hr : ContDiffAt ℝ 2 R (0,q) :=
    contDiffAt_const.add (contDiffAt_fst.smul huc)
  have ho : R (0,q) ∈ oblique := by simpa [R, physical] using rest_oblique
  have hm (j) : ContDiffAt ℝ 2 (M j) (0,q) := by
    have hw := ((magnetosonicRow_smooth j ho).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (0,q) hr
    have hdp := (partial_regular hu).comp (f := fun p => (p.1,G p)) (0,q) hp
    exact hw.clm_apply hdp
  have hd : ContDiffAt ℝ 2 (fun p => ∑ j, speedDerivative i (R p) j * M j p) (0,q) := by
    refine ContDiffAt.sum fun j _ => ?_
    exact (((PlaneEquations.speedDerivative_smooth i j ho).of_le (by decide)).comp _ hr).mul (hm j)
  exact ⟨hr.prodMk (hl.prodMk ((hl.mul (hm i)).prodMk (hl.mul hd))), hm⟩

theorem traces_derivative {Z : Family → ℝ → Scalar} (h : ∀ j, Slab U (Z j) j T)
    (i : Family) (q : Point) (ht : q.1 < T) (ha : |q.2| + 9 ≤ q.1) :
    HasDerivAt (fun ε => traces U (Z i) i (ε,q)) (traceCoefficients i q) 0 := by
  have hs : q.1 ∈ Ico 0 T := ⟨by linarith [abs_nonneg q.2],ht⟩
  have hb : |q.2| + 1 ≤ q.1 := by linarith
  have hv := (h i).entry_coefficients ht (by linarith [abs_nonneg q.2]) hb
  exact ((h i).state_coefficient hs hb).prodMk
    (hv.1.prodMk (hv.2.prodMk (rateJ_coefficient h i ht ha)))


private theorem cubic {x b d C : ℝ} (he : 0 ≤ ε)
    (h : |x - (b + ε * d)| ≤ C * ε^2) :
    |ε * x - (ε * b + ε^2 * d)| ≤ C * ε^3 := by
  rw [show ε * x - (ε * b + ε^2 * d) = ε * (x - (b + ε * d)) by ring,
    abs_mul, abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left h he).trans_eq (by ring)

/-- Four entry expansions with constants uniform on compact subsets of
the separated part of a fixed regular slab. Only bounded times occur. -/
theorem entry_estimates {Z : Family → ℝ → Scalar} (h : ∀ j, Slab U (Z j) j T)
    (i : Family) {K : Set Point} (hK : IsCompact K)
    (hT : ∀ q ∈ K, q.1 < T) (ha : ∀ q ∈ K, |q.2| + 9 ≤ q.1) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ K,
      ‖physical ε (U ε (graph (Z i ε) q)) -
        (rest + ε • (projected i q.2 • column i rest))‖ ≤ C * ε^2 ∧
      |spacing (Z i ε) q - (1 + ε * (q.1 * compression rest profile i q.2 + B i q.2))| ≤
        C * ε^2 ∧
      |PlaneEquations.amplitude i (physical ε ∘ U ε) (Z i ε) q -
        (ε * deriv (projected i) q.2 + ε^2 * V₂ i q.2)| ≤ C * ε^3 ∧
      |fderiv ℝ (spacing (Z i ε)) q (1,0) -
        (ε * compression rest profile i q.2 + ε^2 * Q i q.2)| ≤ C * ε^3 := by
  have hs (q) (hq : q ∈ K) : q.1 ∈ Ioo 0 T :=
    ⟨by linarith [ha q hq, abs_nonneg q.2], hT q hq⟩
  have hs' (q) (hq : q ∈ K) : q.1 ∈ Ico 0 T := ⟨(hs q hq).1.le,hT q hq⟩
  obtain ⟨C,hC,hb⟩ := quadratic hK (fun q hq => ((h i).traces_regular q (hs' q hq)).1)
    (fun q hq => traces_derivative h i q (hT q hq) (ha q hq))
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, hb,
    eventually_nhdsWithin_of_eventually_nhds (h i).system] with ε hε hx he
  intro q hq
  have hu := (he (graph (Z i ε) q) (hs q hq)).1
  have hy := (he q (hs q hq)).2
  have hc := hx q hq
  have h₀ : stateAt U (Z i) q.2 (0,q.1) = rest := by simp [stateAt, physical]
  have h₁ : |q.2| + 1 ≤ q.1 := by linarith [ha q hq]
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, traces, traceCoefficients, h₀, (h i).zero_J (hs' q hq) q.2,
    (h i).zero_V (hs q hq) q.2, (h i).rateJ_zero (hs q hq) h₁, Real.norm_eq_abs,
    smul_eq_mul] at hc
  refine ⟨hc.1, hc.2.1, ?_, ?_⟩
  · have hev : PlaneEquations.amplitude i (physical ε ∘ U ε) (Z i ε) q =
        ε * V U (Z i) q.2 i (ε,q.1) := by
      rw [PlaneEquations.amplitude, mode_scale hu.diff]
      change _ = ε * (spacing (Z i ε) q * mode ε (U ε) i (graph (Z i ε) q))
      ring
    rw [hev]
    exact cubic (le_of_lt hε) hc.2.2.1
  · rw [hu.spacing_eq hy]
    exact cubic (le_of_lt hε) hc.2.2.2


/-- The first nontrivial smallness gain in an incoming mode. No bound
on the second variation or on this trace is assumed. -/
theorem weak_estimates {Z : Family → ℝ → Scalar} (h : ∀ j, Slab U (Z j) j T)
    {i j : Family} (hij : i ≠ j) {K : Set Point} (hK : IsCompact K)
    (hT : ∀ q ∈ K, q.1 < T) (ha : ∀ q ∈ K, |q.2| + 9 ≤ q.1) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ K,
      |PlaneEquations.wave (physical ε ∘ U ε) j (graph (Z i ε) q)| ≤ C * ε^3 := by
  have hs (q) (hq : q ∈ K) : q.1 ∈ Ioo 0 T :=
    ⟨by linarith [ha q hq, abs_nonneg q.2], hT q hq⟩
  have hs' (q) (hq : q ∈ K) : q.1 ∈ Ico 0 T := ⟨(hs q hq).1.le,hT q hq⟩
  obtain ⟨C,hC,hb⟩ := quadratic hK (d := fun _ => 0)
    (fun q hq => ((h i).traces_regular q (hs' q hq)).2 j)
    (fun q hq => (h i).weak_coefficient (h j) hij (hT q hq) (ha q hq))
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, hb,
    eventually_nhdsWithin_of_eventually_nhds (h i).system] with ε hε hx he
  intro q hq
  have hu := (he (graph (Z i ε) q) (hs q hq)).1
  have h₁ : |q.2| + 1 ≤ q.1 := by linarith [ha q hq]
  have h₀ := ((h i).zero_W (hs q hq) q.2 j).trans (other_wave_zero hij h₁)
  have hc := hx q hq
  change ‖W U (Z i) q.2 j (ε,q.1) - (W U (Z i) q.2 j (0,q.1) + ε • (0:ℝ))‖ ≤ _ at hc
  rw [Real.norm_eq_abs, h₀, smul_zero, add_zero, sub_zero] at hc
  rw [mode_scale hu.diff, abs_mul, abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left hc (le_of_lt hε)).trans_eq (by ring)


end Slab
end Scaled

namespace SmoothFamily
open Interaction PlaneBlock
open PlaneEquations (Point Field Scalar)

variable {A : ℝ × Point → State} {T ε : ℝ} {z : Point}

private theorem partial_eq (h : DifferentiableAt ℝ A (ε,z)) (v : Point) :
    fderiv ℝ (fun y => A (ε,y)) z v = fderiv ℝ A (ε,z) (0,v) := by
  have hd := h.hasFDerivAt.comp (f := fun y => (ε,y)) z
    ((hasFDerivAt_const ε z).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun hd.fderiv v

/-- The four coplanar equations in physical coordinates suffice for the
first variation. No reduced equation for the variation is required. -/
theorem of_physical
    (hr : ∀ z, z.1 ∈ Ico 0 T → ContDiffAt ℝ 2 A (0,z))
    (hb : ∀ z, z.1 ∈ Ico 0 T → A (0,z) = rest)
    (hi : ∀ x, ∀ᶠ ε in 𝓝 (0:ℝ), A (ε, (0,x)) = data ε x)
    (hp : ∀ z, z.1 ∈ Ioo 0 T → ∀ᶠ ε in 𝓝 (0:ℝ),
      PlaneEquations.SolutionAt 1 (fun y => A (ε,y)) z) :
    SmoothFamily A T := by
  refine ⟨hr,hb,hi,?_⟩
  intro z hz
  have hc := (continuousAt_id' (0:ℝ)).prodMk (continuousAt_const (y := z))
  filter_upwards [hp z hz, hc.tendsto.eventually
    ((hr z ⟨hz.1.le,hz.2⟩).eventually (by decide))] with ε hu he
  have hd := he.differentiableAt (by decide)
  rw [← partial_eq hd, ← partial_eq hd, hu.ambient.self_of_nhds, neg_add_cancel]

/-- First-order approximations in Eulerian coordinates, uniformly on a
compact set of interior events. Only one extra derivative is needed near
the compact set to bound the wave remainder. -/
theorem linear_estimates (h : SmoothFamily A T) (i : Family)
    {K : Set Point} (hK : IsCompact K) (ht : ∀ z ∈ K, z.1 ∈ Ioo 0 T)
    (hr : ∀ z ∈ K, ContDiffAt ℝ 3 A (0,z)) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ K,
      ‖A (ε,z) - (rest + ε • state z)‖ ≤ C * ε^2 ∧
      |PlaneEquations.wave (fun y => A (ε,y)) i z -
        ε * deriv (projected i) (z.2 - i.c * z.1)| ≤ C * ε^2 := by
  let F := fun p : ℝ × Point => (A p, PlaneEquations.wave (fun y => A (p.1,y)) i p.2)
  have ht' (z) (hz : z ∈ K) : z.1 ∈ Ico 0 T := ⟨(ht z hz).1.le,(ht z hz).2⟩
  have hf (z) (hz : z ∈ K) : ContDiffAt ℝ 2 F (0,z) := by
    have ho : A (0,z) ∈ oblique := by rw [h.base z (ht' z hz)]; exact rest_oblique
    have ha := (hr z hz).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    have hw := ((magnetosonicRow_smooth i ho).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (0,z) ha
    have hd := Scaled.partial_regular (A := fun ε y => A (ε,y)) (y := (0,z)) (hr z hz)
    exact ha.prodMk (hw.clm_apply hd)
  have hd (z) (hz : z ∈ K) : HasDerivAt (fun ε => F (ε,z)) (state z,wave i z) 0 := by
    refine (h.state_deriv (ht' z hz)).prodMk ((h.wave_deriv (ht z hz) i).congr_of_eventuallyEq ?_)
    have hc := (continuousAt_id' (0:ℝ)).prodMk (continuousAt_const (y := z))
    filter_upwards [hc.tendsto.eventually ((hr z hz).eventually (by decide))] with ε he
    change magnetosonicRow i (A (ε,z)) (fderiv ℝ (fun y => A (ε,y)) z (0,1)) = _
    rw [partial_eq (he.differentiableAt (by decide))]
  obtain ⟨C,hC,hb⟩ := Scaled.Slab.quadratic hK (d := fun z => (state z,wave i z)) hf hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with ε he
  intro z hz
  have h₀ : PlaneEquations.wave (fun y => A (0,y)) i z = 0 := by
    change magnetosonicRow i (A (0,z)) (fderiv ℝ (fun y => A (0,y)) z (0,1)) = 0
    rw [partial_eq ((hr z hz).differentiableAt (by decide)), h.base_zero (ht z hz), map_zero]
  have hc := he z hz
  simpa only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, F, h₀, h.base z (ht' z hz), smul_eq_mul, zero_add,
    Real.norm_eq_abs, wave_eq, label_apply] using hc
end SmoothFamily


namespace Scaled
open PlaneBlock Interaction
open PlaneEquations (Point Field Scalar CharacteristicAt)

/-- At nonzero amplitude the scaled equation is exactly the physical
plane system. The only cancellation is division by the nonzero scalar. -/
theorem At.of_physical {ε : ℝ} {F : Field} {z : Point} (he : ε ≠ 0)
    (h : PlaneEquations.SolutionAt 1 (physical ε ∘ F) z) : At ε F z := by
  have hs : ContDiffAt ℝ 2 F z := by
    have h₁ := (h.smooth.sub (contDiffAt_const (c := rest))).const_smul (ε⁻¹)
    simpa only [Function.comp_def, physical, add_sub_cancel_left, inv_smul_smul₀ he] using h₁
  refine ⟨hs,h.admissible,?_,?_⟩
  · filter_upwards [h.plane] with y hy
    simpa [mem_tangent, Plane, Function.comp_def, physical, PiLp.add_apply,
      PiLp.smul_apply, he] using hy
  · filter_upwards [h.ambient, hs.eventually (by decide)] with y hy hf
    have hd := (physical_deriv ε (F y)).comp y (hf.differentiableAt (by decide)).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, map_smul, ← smul_neg] at hy
    exact smul_right_injective State he hy

/-- It suffices to solve the unscaled MHD system and its characteristic
equation. The quotient of the perturbation by ε is assumed to extend
jointly with three derivatives. Its value and its equation at ε = 0 are
both forced by the linearized Cauchy problem. -/
theorem Slab.of_physical {U : ℝ → Field} {Y : ℝ → Scalar} {i : Family} {T : ℝ} (hT : 0 < T)
    (hf : ∀ z : Point, z.1 ∈ Ico 0 T → ContDiffAt ℝ 3 (Function.uncurry U) (0,z))
    (hc : ∀ q : Point, q.1 ∈ Ico 0 T → ContDiffAt ℝ 3 (Function.uncurry Y) (0,q))
    (hi : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ a, physical ε (U ε (0,a)) = data ε a ∧ Y ε (0,a) = a)
    (hp : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z : Point, z.1 ∈ Ioo 0 T →
      PlaneEquations.SolutionAt 1 (physical ε ∘ U ε) z ∧
      CharacteristicAt i (physical ε ∘ U ε) (Y ε) z) :
    Slab U Y i T := by
  let A := fun p : ℝ × Point => physical p.1 (U p.1 p.2)
  have hu : SmoothFamily A T := by
    apply SmoothFamily.of_physical
    · intro z hz
      exact contDiffAt_const.add
        (contDiffAt_fst.smul ((hf z hz).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)))
    · intro z _
      simp [A, physical]
    · intro a
      exact hi.mono fun _ he => (he a).1
    · intro z hz
      exact hp.mono fun _ he => (he z hz).1
  have h₀ (z : Point) (hz : z.1 ∈ Ico 0 T) : U 0 z = state z := by
    have hd := ((hf z hz).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ => (ε,z)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _))
    have h₁ := ((hasDerivAt_id' (0:ℝ)).smul hd).const_add rest
    simp only [zero_smul, one_smul, zero_add] at h₁
    exact h₁.unique (hu.state_deriv hz)
  refine ⟨hf,hc,?_,?_⟩
  · filter_upwards [hi] with ε he
    intro a
    refine ⟨?_,(he a).2⟩
    by_cases hε : ε = 0
    · subst ε
      exact (h₀ (0,a) ⟨le_rfl,hT⟩).trans (state_initial a)
    · exact smul_right_injective State hε (add_left_cancel (he a).1)
  · filter_upwards [hp] with ε he
    intro z hz
    refine ⟨?_,(he z hz).2⟩
    by_cases hε : ε = 0
    · subst ε
      have hn : U 0 =ᶠ[𝓝 z] state := by
        filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds hz.1 hz.2)] with y hy
        exact h₀ y ⟨hy.1.le,hy.2⟩
      refine ⟨((state_smooth.contDiffAt).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq hn,
        (he z hz).1.admissible, hn.mono fun y hy => hy.symm ▸ state_tangent y, ?_⟩
      filter_upwards [hn.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq, physical, zero_smul, add_zero]
      exact eq_neg_of_add_eq_zero_left (equation y)
    · exact At.of_physical hε (he z hz).1

end Scaled
end MHDFourCusp.MHD.Linearized
end

