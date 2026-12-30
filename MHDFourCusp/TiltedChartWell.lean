import MHDFourCusp.TiltedChartCover
import FullCuspSine

/-!
# From unreduced physical spacing to the angular test

Only the label interval of the actual cell is minimized over. Values of an
ambient spacing away from the top are used for derivatives, never to extend
the solution beyond contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp FullCover FullLeaves FullSchur Set Filter Topology
open scoped ContDiff

variable {A B : Cusp.Strip.Point 2} {i : Family} {ε r k K δ μ η κ : ℝ}
    {h : History (Icc A B) i ε} {p : Slope} {y₀ : Angles}
    {J : FullSine.W → ℝ} {x : Well.Space}

/-- The phase uses the same two coordinates as the physical clock. -/
def angleFrom (y₀ : Angles) (y : Icc A B) : Angles := fun j => y.val j.succ - y₀ j

/-- Unreduced derivatives at one time and two sine coordinates. The
mixed estimates need hold only at stationary labels, not along a given
choice of minimizers. The sign and curvature tests use the full fibre. -/
structure RawFiber (J : FullSine.W → ℝ) (x : Well.Space) (r k K δ μ : ℝ) : Prop where
  smooth : ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 J (x,a)
  edge : Ja J (x,-r) < 0 ∧ 0 < Ja J (x,r)
  bend : ∀ a ∈ Icc (-r) r,
    k < hess J (x,a) (vertical Well.Space) (vertical Well.Space)
  critical : ∀ a ∈ Ioo (-r) r, Ja J (x,a) = 0 →
    fderiv ℝ J (x,a) (Well.axis,0) ≤ -μ ∧ RawBlocks (hess J (x,a)) K δ

private theorem bend_cont {w : FullSine.W} (c : ContDiffAt ℝ 2 J w) :
    ContinuousAt (fun v => hess J v (vertical Well.Space) (vertical Well.Space)) w := by
  have sd := (c.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
  exact ((sd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt

/-- Strict room at each point of the compact interval suffices: there
is no assumed tube of convexity, even on the far side of contact. -/
theorem RawFiber.convex (d : RawFiber J x r k K δ μ) (hr : 0 < r) (hk : 0 < k) :
    ∀ᶠ v in 𝓝 x, ConvexFiber J r k v := by
  have all : ∀ᶠ v in 𝓝 x, ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 J (v,a) ∧
      k < hess J (v,a) (vertical Well.Space) (vertical Well.Space) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro a ha
    have c := d.smooth a ha
    exact (c.eventually (by simp)).and ((bend_cont c).eventually (lt_mem_nhds (d.bend a ha)))
  have line (a : ℝ) (ha : a ∈ Icc (-r) r) : ContinuousAt (fun v => Ja J (v,a)) x :=
    (Ja_derivative (d.smooth a ha)).continuousAt.comp (x := x) (f := fun v => (v,a))
      (continuousAt_id.prodMk continuousAt_const)
  have lr := neg_le_self hr.le
  filter_upwards [all,(line (-r) (left_mem_Icc.mpr lr)).eventually (gt_mem_nhds d.edge.1),
    (line r (right_mem_Icc.mpr lr)).eventually (lt_mem_nhds d.edge.2)] with v hv hl hh
  exact ⟨hr,hk,⟨hl,hh⟩,fun a ha => (hv a ha).1,fun a ha => (hv a ha).2.le⟩

/-- Value comparison, including the two closed faces. No upper vertical
derivative bound is charged in the Schur estimate. -/
theorem fiber_gap (d : ConvexFiber J r k x) {a : ℝ} (ha : a ∈ Icc (-r) r) :
    FullSchur.minimum J r x + k/2*(a-pick J r x)^2 ≤ J (x,a) := by
  let b := fun u : ℝ => hess J (x,u) (vertical Well.Space) (vertical Well.Space)
  have cont : ContinuousOn b (Icc (-r) r) :=
    fun u hu => ((bend_cont (d.smooth u hu)).comp (x := u) (f := fun t => (x,t))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have t := SimpleWave.fiber_taylor (f := fun t => J (x,t)) (g := fun t => Ja J (x,t))
    (k := b) (C := C) (c := k) d.mem ha (fun t ht =>
      ⟨d.first t ht,d.second t ht,d.lower t ht,(le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hC t ht)⟩)
  simpa only [FullSchur.minimum,envelope,d.root,zero_mul,add_zero] using t.1

/-- Every point of the open sine patch is represented on *each*
longitudinal slice, including angles crossing a period seam. -/
theorem angle_label (lo : ∀ j : Fin 2, A j.succ = 0)
    (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi) (y₀ : Angles) {z : Well.Z}
    (hz : Well.inWell z) {a : ℝ} (ha : a ∈ Icc (A 0) (B 0)) :
    ∃ y : Icc A B, y.val 0 = a ∧ Well.coords (angleFrom y₀ y) = z ∧
      ∀ j, 0 < Real.cos (angleFrom y₀ y j) := by
  have per (j : Fin 2) : Function.Periodic
      (fun t => (Real.sin (t-y₀ j),Real.cos (t-y₀ j))) (2*Real.pi) := by
    intro t
    simp only [add_sub_right_comm t (2*Real.pi),Real.sin_add_two_pi,Real.cos_add_two_pi]
  choose v hv eq using fun j => (per j).exists_mem_Ico₀ Real.two_pi_pos
    (Real.arcsin (FullSine.coord z j) + y₀ j)
  let u : Cusp.Strip.Point 2 := Fin.cases a v
  have hu : u ∈ Icc A B := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact ha.1
      | succ j => simpa [u,lo j] using (hv j).1
    · intro j
      cases j using Fin.cases with
      | zero => exact ha.2
      | succ j => simpa [u,hi j] using (hv j).2.le
  let y : Icc A B := ⟨u,hu⟩
  have tr (j : Fin 2) : Real.sin (angleFrom y₀ y j) = FullSine.coord z j ∧
      Real.cos (angleFrom y₀ y j) = Well.cap (FullSine.coord z j) := by
    obtain ⟨l,u'⟩ := abs_lt.mp (FullSine.open_angle hz j)
    simpa only [angleFrom,y,u,Fin.cases_succ,add_sub_cancel_right,
      Real.sin_arcsin l.le u'.le,Real.cos_arcsin,Prod.mk.injEq,Well.cap] using (eq j).symm
  exact ⟨y,rfl,Prod.ext (tr 0).1 (tr 1).1,fun j =>
    (Well.cap_pos (FullSine.open_angle hz j)).trans_eq (tr j).2.symm⟩

/-- Agreement is needed only on the positive-cosine branch.
Nonnegativity on the entire patch follows from the original slice. -/
theorem slice_of_raw {s : ℝ} {V : Icc A B → ℝ} (hs : 0 < s) (nn : ∀ y, 0 ≤ V y)
    (hκ : 0 < κ) (hp : ‖p‖ ≤ κ) (hr : 0 < r) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hK : δ ≤ K)
    (left : A 0 = -r) (right : B 0 = r)
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (budget : 2 * ((K*loss k K)*(9*s*κ)^2 + 2*(δ*loss k K)*(9*s*κ) + δ*loss k K) ≤ η)
    (trace : ∀ y : Icc A B, (∀ j, 0 < Real.cos (angleFrom y₀ y j)) →
      Well.inWell (Well.coords (angleFrom y₀ y)) →
      J (Well.point κ s p (Well.coords (angleFrom y₀ y)),y.val 0) = V y)
    (jets : ∀ z, Well.inWell z → RawFiber J (Well.point κ s p z) r k K δ μ) :
    SliceTest s V (angleFrom y₀) κ μ η p := by
  refine ⟨FullSchur.minimum J r,?_,?_,?_⟩
  · intro y hy
    have cv := ((jets _ (Well.inside hy)).convex hr hk).self_of_nhds
    have mem : y.val 0 ∈ Icc (-r) r := by
      rw [← left,← right]
      exact ⟨y.property.1 0,y.property.2 0⟩
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hk).le (sq_nonneg _))).trans
      ((fiber_gap cv mem).trans_eq
        (trace y (fun j => (by norm_num : (0:ℝ) < 1/5).trans_le (hy j)) (Well.inside hy)))
  · intro z hz
    have cv := ((jets z hz).convex hr hk).self_of_nhds
    obtain ⟨y,ha,he,hy⟩ := angle_label lo hi y₀ hz (a := pick J r (Well.point κ s p z))
      (by rw [left,right]; exact cv.mem)
    have eq := trace y hy (by rwa [he])
    rw [ha,he] at eq
    exact (nn y).trans_eq eq.symm
  · intro z hz
    have cv := (jets z hz).convex hr hk
    have d := (jets z hz).critical _ cv.self_of_nhds.spec.1 cv.self_of_nhds.root
    exact minimum_jet hκ hs hp hz hδ hK cv budget d.1 d.2

theorem well_of_raw (hκ : 0 < κ) (hp : ‖p‖ ≤ κ) (hr : 0 < r) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hK : δ ≤ K)
    (left : A 0 = -r) (right : B 0 = r)
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (budget : 2 * ((K*loss k K)*(9*h.T*κ)^2 + 2*(δ*loss k K)*(9*h.T*κ) + δ*loss k K) ≤ η)
    (trace : ∀ y : Icc A B, (∀ j, 0 < Real.cos (angleFrom y₀ y j)) →
      Well.inWell (Well.coords (angleFrom y₀ y)) →
      J (Well.point κ h.T p (Well.coords (angleFrom y₀ y)),y.val 0) = h.G y)
    (jets : ∀ z, Well.inWell z → RawFiber J (Well.point κ h.T p z) r k K δ μ) :
    h.WellTest (angleFrom y₀) κ μ η p := by
  exact Or.inl (slice_of_raw h.positive h.last.nonneg hκ hp hr hk hδ hK left right lo hi budget trace jets)

open FullSine (X et ea ey)
variable {f : X → ℝ}

/-- An ordinary, unwrapped transverse angle. -/
def liftAngle (y₀ : Angles) (z : Well.Z) : Angles :=
  fun j => y₀ j + Real.arcsin (FullSine.coord z j)

private theorem sine_at (y₀ : Angles) (x : Well.Space) (a : ℝ) :
    FullSine.sine y₀ 1 (x,a) = (x.1,liftAngle y₀ x.2,a) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  simp [FullSine.sine,liftAngle]

/-- Only one order of mixed partials is tested. There is no hypothesis
on a derivative of a reduced spacing, or on a derivative of a label. -/
structure AngularBlocks (f : X → ℝ) (v : X) (K δ : ℝ) : Prop where
  angle : ∀ j, |fderiv ℝ f v (ey j)| ≤ δ
  tt : |hess f v et et| ≤ K
  ta : |hess f v et ea| ≤ K
  ty : ∀ j, |hess f v et (ey j)| ≤ δ
  ay : ∀ j, |hess f v ea (ey j)| ≤ δ
  yy : ∀ j l, |hess f v (ey j) (ey l)| ≤ δ

theorem AngularBlocks.physical {v : X} (d : AngularBlocks f v K δ)
    (c : ContDiffAt ℝ 2 f v) (time : fderiv ℝ f v et ≤ -μ) :
    FullSine.Physical f v K δ μ := by
  have symm (u w : X) : hess f v u w = hess f v w u := c.isSymmSndFDerivAt (by simp) u w
  exact ⟨c,time,d.angle,d.tt,d.ta,by rw [symm]; exact d.ta,d.ty,
    fun j => by rw [symm]; exact d.ty j,d.ay,fun j => by rw [symm]; exact d.ay j,d.yy⟩

/-- A fibre at fixed physical elapsed time and ordinary transverse angles.
Only at a critical label are the mixed estimates needed. -/
structure FiberBounds (f : X → ℝ) (t : ℝ) (θ : Angles) (r k K δ : ℝ) : Prop where
  edge : fderiv ℝ f (t,θ,-r) ea < 0 ∧ 0 < fderiv ℝ f (t,θ,r) ea
  bend : ∀ a ∈ Icc (-r) r, k < hess f (t,θ,a) ea ea
  critical : ∀ a ∈ Ioo (-r) r, fderiv ℝ f (t,θ,a) ea = 0 → AngularBlocks f (t,θ,a) K δ

structure PhysicalFiber (f : X → ℝ) (t : ℝ) (θ : Angles) (r k K δ : ℝ) : Prop
    extends FiberBounds f t θ r k K δ where
  smooth : ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 f (t,θ,a)

theorem PhysicalFiber.raw (d : PhysicalFiber f x.1 (liftAngle y₀ x.2) r k K δ)
    (hr : 0 < r) (hz : Well.inWell x.2)
    (time : ∀ a ∈ Ioo (-r) r, fderiv ℝ f (x.1,liftAngle y₀ x.2,a) et ≤ -μ) :
    RawFiber (f ∘ FullSine.sine y₀ 1) x r k K (584*δ) μ := by
  have sd (a : ℝ) (ha : a ∈ Icc (-r) r) :
      ContDiffAt ℝ 2 f (FullSine.sine y₀ 1 (x,a)) := by
    rw [sine_at]
    exact d.smooth a ha
  have label (a : ℝ) (ha : a ∈ Icc (-r) r) :
      Ja (f ∘ FullSine.sine y₀ 1) (x,a) = fderiv ℝ f (x.1,liftAngle y₀ x.2,a) ea := by
    rw [Ja,FullSine.first (w := (x,a)) hz (sd a ha),FullSine.tangent_label,sine_at]
  refine ⟨fun a ha => (sd a ha).comp _ (FullSine.chart_smooth hz _ _),?_,?_,?_⟩
  · rw [label _ (left_mem_Icc.mpr (neg_le_self hr.le)),
      label _ (right_mem_Icc.mpr (neg_le_self hr.le))]
    exact d.edge
  · intro a ha
    rw [FullSine.second (w := (x,a)) hz (sd a ha),FullSine.tangent_label,
      FullSine.acceleration_label_left,map_zero,add_zero,sine_at]
    exact d.bend a ha
  · intro a ha zero
    have hi := Ioo_subset_Icc_self ha
    rw [label _ hi] at zero
    have phys : FullSine.Physical f (FullSine.sine y₀ 1 (x,a)) K δ μ := by
      rw [sine_at]
      exact (d.critical a ha zero).physical (d.smooth a hi) (time a ha)
    refine ⟨phys.compression hz,?_⟩
    simpa only [show FullSine.cost 1 = 584 by norm_num [FullSine.cost]] using
      phys.raw (R := 1) (fun j => by simp) hz

/-- For positive cosine the graph height in the well is the actual
tilted physical time, including in the fringe where cos is below 1/5. -/
theorem well_time {θ : Angles} (hc : ∀ j, 0 < Real.cos (θ j)) (κ T : ℝ) (p : Slope) :
    Well.H κ T p (Well.coords θ) = T * speed κ p θ := by
  have cap (j : Fin 2) : Well.cap (Real.sin (θ j)) = Real.cos (θ j) := by
    rw [Well.cap,show 1-Real.sin (θ j)^2 = Real.cos (θ j)^2 by
      linarith only [Real.sin_sq_add_cos_sq (θ j)], Real.sqrt_sq (hc j).le]
  simp only [Well.H,Well.coords,cap,speed,FullCover.rate,qCos,FullCover.dot,vSin_apply]

/-- The error is charged in ordinary physical coordinates, before
composition with the inverse sine and before the Schur complement. -/
def wellCost (T κ k K δ : ℝ) :=
  2 * ((K*loss k K)*(9*T*κ)^2 + 2*(584*δ*loss k K)*(9*T*κ) + 584*δ*loss k K)

theorem slice_of_physical {s : ℝ} {V : Icc A B → ℝ} (hs : 0 < s) (nn : ∀ y, 0 ≤ V y)
    (hκ : 0 < κ) (hp : ‖p‖ ≤ κ) (hr : 0 < r) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hK : 584*δ ≤ K)
    (left : A 0 = -r) (right : B 0 = r)
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (budget : wellCost s κ k K δ ≤ η)
    (trace : ∀ y : Icc A B, (∀ j, 0 < Real.cos (angleFrom y₀ y j)) →
      Well.inWell (Well.coords (angleFrom y₀ y)) →
      f (s * speed κ p (angleFrom y₀ y),liftAngle y₀ (Well.coords (angleFrom y₀ y)),y.val 0)
        = V y)
    (jets : ∀ z, Well.inWell z →
      PhysicalFiber f (Well.H κ s p z) (liftAngle y₀ z) r k K δ)
    (time : ∀ z, Well.inWell z → ∀ a ∈ Ioo (-r) r,
      fderiv ℝ f (Well.H κ s p z,liftAngle y₀ z,a) et ≤ -μ) :
    SliceTest s V (angleFrom y₀) κ μ η p := by
  apply slice_of_raw hs nn (J := f ∘ FullSine.sine y₀ 1) (δ := 584*δ)
    hκ hp hr hk (by positivity) hK left right lo hi budget
  · intro y hc hz
    rw [Function.comp_apply,sine_at,Well.point]
    exact (congrArg (fun t => f (t,liftAngle y₀ (Well.coords (angleFrom y₀ y)),y.val 0))
      (well_time hc κ s p)).trans (trace y hc hz)
  · intro z hz
    exact PhysicalFiber.raw (x := Well.point κ s p z) (jets z hz) hr hz (time z hz)

theorem well_of_physical (hκ : 0 < κ) (hp : ‖p‖ ≤ κ) (hr : 0 < r) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hK : 584*δ ≤ K)
    (left : A 0 = -r) (right : B 0 = r)
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (budget : wellCost h.T κ k K δ ≤ η)
    (trace : ∀ y : Icc A B, (∀ j, 0 < Real.cos (angleFrom y₀ y j)) →
      Well.inWell (Well.coords (angleFrom y₀ y)) →
      f (h.T * speed κ p (angleFrom y₀ y),liftAngle y₀ (Well.coords (angleFrom y₀ y)),y.val 0)
        = h.G y)
    (jets : ∀ z, Well.inWell z →
      PhysicalFiber f (Well.H κ h.T p z) (liftAngle y₀ z) r k K δ)
    (time : ∀ z, Well.inWell z → ∀ a ∈ Ioo (-r) r,
      fderiv ℝ f (Well.H κ h.T p z,liftAngle y₀ z,a) et ≤ -μ) :
    h.WellTest (angleFrom y₀) κ μ η p := by
  exact Or.inl (slice_of_physical h.positive h.last.nonneg hκ hp hr hk hδ hK left right lo hi
    budget trace jets time)

/-- Raywise agreement needs no differentiable continuation of the
solution. The signed physical rate is forced by the one-sided cone. -/
theorem extension_rate {y : Icc A B} {θ : Angles} {g a : ℝ}
    (smooth : DifferentiableAt ℝ f (h.T*g,θ,a))
    (same : ∀ᶠ s in 𝓝[<] h.T, f (s*g,θ,a) = h.J s y) :
    f (h.T*g,θ,a) = h.G y ∧
      g * fderiv ℝ f (h.T*g,θ,a) et ≤ -(clockFactor i*ε) := by
  have line : HasDerivAt (fun s : ℝ => (s*g,θ,a)) (g • et) h.T := by
    simpa [FullSine.et] using
      ((hasDerivAt_id' h.T).mul_const g).prodMk (hasDerivAt_const h.T (θ,a))
  have df : HasDerivAt (fun s : ℝ => f (s*g,θ,a)) (g * fderiv ℝ f (h.T*g,θ,a) et) h.T := by
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using
      smooth.hasFDerivAt.comp_hasDerivAt h.T line
  have eq : f (h.T*g,θ,a) = h.G y := tendsto_nhds_unique
    (df.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h.last.limit.tendsto_at y).congr' (same.mono fun _ hs => hs.symm))
  refine ⟨eq,?_⟩
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp df).mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Ico_mem_nhdsLT h.positive,same] with s hs he
  rw [slope_def_field,he,eq,div_le_iff_of_neg (sub_neg.mpr hs.2)]
  linarith only [(h.last.cone s hs y).1]

/-- Use a common horizon, not the still unknown contact time. -/
theorem wellCost_horizon (h : History (Icc A B) i ε) (hκ : 0 < κ) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hK : 584*δ ≤ K) :
    wellCost h.T κ k K δ ≤ wellCost ((51/49)*ε^50) κ k K δ := by
  have ht : h.T ≤ (51/49)*ε^50 := by simpa only [sub_zero] using h.last.duration
  have hT := h.positive
  have hK' : 0 ≤ K := (mul_nonneg (by norm_num : (0:ℝ) ≤ 584) hδ).trans hK
  unfold wellCost loss
  gcongr

/-- Local identification in the ordinary angular lift, on the open
history only. Time in the ambient spacing is elapsed physical time
since the common entrance. -/
def Follows (h : History (Icc A B) i ε) (f : X → ℝ) (y₀ : Angles) (κ : ℝ) (p : Slope) : Prop :=
  ∀ y : Icc A B, (∀ j, 0 < Real.cos (angleFrom y₀ y j)) →
    Well.inWell (Well.coords (angleFrom y₀ y)) →
    ∀ᶠ s in 𝓝[<] h.T,
      f (s * speed κ p (angleFrom y₀ y),liftAngle y₀ (Well.coords (angleFrom y₀ y)),y.val 0)
        = h.J s y

/-- The physical version using only an open-prefix identification.
Neither the time derivative bound nor agreement on the terminal slice
is an input. The error can be budgeted before the clock stops. -/
theorem well_of_extension (he : 0 < ε) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/12)
    (hp : ‖p‖ ≤ κ) (hr : 0 < r) (hk : 0 < k) (hδ : 0 ≤ δ) (hK : 584*δ ≤ K)
    (left : A 0 = -r) (right : B 0 = r)
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (budget : wellCost ((51/49)*ε^50) κ k K δ ≤ η)
    (same : h.Follows f y₀ κ p)
    (jets : ∀ z, Well.inWell z →
      PhysicalFiber f (Well.H κ h.T p z) (liftAngle y₀ z) r k K δ) :
    h.WellTest (angleFrom y₀) κ (clockFactor i*ε/2) η p := by
  have pair (y : Icc A B) (hc : ∀ j, 0 < Real.cos (angleFrom y₀ y j))
      (hz : Well.inWell (Well.coords (angleFrom y₀ y))) :
      let v : X := (h.T * speed κ p (angleFrom y₀ y),
        liftAngle y₀ (Well.coords (angleFrom y₀ y)),y.val 0)
      f v = h.G y ∧ fderiv ℝ f v et ≤ -(clockFactor i*ε/2) := by
    have mem : y.val 0 ∈ Icc (-r) r := by
      rw [← left,← right]
      exact ⟨y.property.1 0,y.property.2 0⟩
    have c := (jets _ hz).smooth _ mem
    rw [well_time hc] at c
    obtain ⟨value,rate⟩ := extension_rate (c.differentiableAt (by norm_num)) (same y hc hz)
    have sp : 1/2 ≤ speed κ p (angleFrom y₀ y) ∧ speed κ p (angleFrom y₀ y) ≤ 2 :=
      torus_rate hκ hκ₁ hp _
    refine ⟨value,le_of_mul_le_mul_left ?_ ((by norm_num : (0:ℝ) < 1/2).trans_le sp.1)⟩
    exact rate.trans (by
      linarith only [mul_nonneg (sub_nonneg.mpr sp.2) (mul_pos (clockFactor_pos i) he).le])
  apply well_of_physical (f := f) hκ hp hr hk hδ hK left right lo hi
    ((h.wellCost_horizon hκ hk hδ hK).trans budget) (fun y hc hz => (pair y hc hz).1) jets
  intro z hz a ha
  obtain ⟨y,hy,eq,hc⟩ := angle_label lo hi y₀ hz (a := a)
    (by rw [left,right]; exact Ioo_subset_Icc_self ha)
  have v := (pair y hc (by rwa [eq])).2
  rw [← well_time hc,eq,hy] at v
  exact v

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.well_of_raw
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.well_of_physical
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.well_of_extension
