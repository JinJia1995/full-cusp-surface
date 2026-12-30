import MHDFourCusp.GraphRestart

/-!
# A uniform smooth solve across a fixed graph

The reference profile and the radius in the upstream strip norm are fixed
before choosing the graph data. The slope is part of the data measured
in that norm. We decode the state and return to physical spacetime
before stating the Cauchy conclusion.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.GraphRestart
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.StripNorm
open Cauchy.Native PlaneEquations PlaneStep PlaneBlock
open Set Filter
open scoped ContDiff Topology
noncomputable section

def profile (R : ℝ → ℝ) (u : ℝ → State) (x : ℝ) := encode (u x) (deriv R x)

def Flat (f : ℝ → State) := ∃ r : ℝ, ∀ x y : ℝ,
  (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y

abbrev LocalStep := Step op transverse

variable {G H : Set State} {f u : ℝ → State} {B r b : ℝ}
  {R : ℝ → ℝ} {g V : Cauchy.Field}

theorem profile_smooth (hR : ContDiff ℝ ∞ R) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (profile R u) :=
  (decode.contDiff.comp hu).add
    ((contDiff_infty_iff_deriv.mp hR).2.smul contDiff_const)

def lift (R : ℝ → ℝ) (u : ℝ → State) : Cauchy.Field :=
  profile R u ∘ Cartesian.longitudinal 2

theorem lift_periodic (R : ℝ → ℝ) (u : ℝ → State) (i : Fin 2) :
    Function.Periodic (lift R u) (ax.period i) := by
  intro z
  simp only [lift,Function.comp_apply, ax, axes_period, map_add, map_smul]
  simp [Cartesian.longitudinal,e,Pi.single_apply]

theorem lift_event (R : ℝ → ℝ) (u : ℝ → State) (s x : ℝ) (y : Y 2) :
    lift R u (event s x y) = profile R u x := by
  simp [lift]

theorem step (ho : IsOpen G) (hG : G ⊆ domain) (hc : IsCompact H) (hH : H ⊆ G)
    (hf : ContDiff ℝ ∞ f) (flat : Flat f) (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Cauchy.Field, ContDiff ℝ ∞ g →
      (∀ i, Function.Periodic g (ax.period i)) →
      SliceBound ax volume (f ∘ Cartesian.longitudinal 2) H g 0 B →
      ∃ V, LocalStep G r g V := by
  obtain ⟨r,hr,J,_,hJG,_,_,solve⟩ := LocalConstruction.native_regular_step
    zero_lt_one period pos op transverse metric symmetric ho hG hc hH f hf flat B hB
  refine ⟨r,hr,?_⟩
  intro g hg gp gb
  obtain ⟨U,step⟩ := solve 0 g hg gp gb
  refine ⟨U,step.smooth,fun i => ?_,step.trace,?_,?_⟩
  · rw [← axes_period zero_lt_one period pos i]
    exact step.per i
  · intro z hz
    have ht : Cartesian.time 2 z ∈ Icc (0-r) (0+r) := by
      simpa using (show Cartesian.time 2 z ∈ Icc (-r) r from abs_le.mp hz.le)
    obtain ⟨x,Δ,he,per,_⟩ := ax.cylinder_pair (axes_span zero_lt_one period pos)
      step.per step.per z
    exact hJG ((congrArg U he |>.trans (per _)).symm ▸ (step.bounded _ ht).1 x)
  · intro z hz
    exact step.equation z (by simpa using abs_lt.mp hz)

def raw (V : Cauchy.Field) := atY V 0
def physical (V : Cauchy.Field) := decode ∘ raw V

theorem raw_smooth (h : LocalStep G r g V) : ContDiff ℝ ∞ (raw V) :=
  atY_smooth h.smooth 0

theorem physical_smooth (h : LocalStep G r g V) : ContDiff ℝ ∞ (physical V) :=
  decode.contDiff.comp (raw_smooth h)

variable {z : PlaneEquations.Point}

theorem raw_safe (h : LocalStep G r g V) (hz : |z.1| < r) : raw V z ∈ G :=
  h.safe _ (by simpa)

theorem raw_equation (h : LocalStep G r g V) (hz : |z.1| < r) :
    fderiv ℝ (raw V) z (1,0) + op (raw V z) (fderiv ℝ (raw V) z (0,1)) = 0 := by
  unfold raw
  rw [(atY_deriv h.smooth 0 z).1, (atY_deriv h.smooth 0 z).2]
  have he := h.equation (event z.1 z.2 0) (by simpa)
  simpa [Reg.PhysicalEquation,directions,Chain.directional,atY,transverse] using he

theorem stationary (h : LocalStep G r g V) (hG : G ⊆ domain) (i : Slot)
    (hi : mask i = 0) (hz : |z.1| < r) :
    raw V z i = g (event 0 z.2 0) i := by
  let F (t : ℝ) := coord i (raw V (t,z.2))
  have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt F 0 t := by
    have line : HasDerivAt (fun s => (s,z.2)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
    have d := ((raw_smooth h).differentiable (by simp) (t,z.2)).hasFDerivAt
    have hf := (coord i).hasFDerivAt.comp_hasDerivAt t (d.comp_hasDerivAt t line)
    have he := congrArg (coord i) (raw_equation h (z := (t,z.2)) (abs_lt.mpr ht))
    rw [map_add,map_zero] at he
    have heq : coord i (fderiv ℝ (raw V) (t,z.2) (1,0)) = 0 := by
      have hg := hG (raw_safe h (z := (t,z.2)) (abs_lt.mpr ht))
      simpa only [coord_apply,op_frozen hg _ i hi,add_zero] using he
    rw [heq] at hf
    exact hf
  have hr : 0 < r := (abs_nonneg _).trans_lt hz
  have hh := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hd t ht).deriv,norm_zero])
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)
    (show z.1 ∈ Ioo (-r) r from abs_lt.mp hz)
  rw [zero_mul] at hh
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))).trans (congrArg (coord i) (h.trace (event 0 z.2 0) (time_event _ _ _)))

theorem raw_trace (h : LocalStep G r (lift R u) V) (x : ℝ) :
    raw V (0,x) = profile R u x :=
  (h.trace (event 0 x 0) (time_event _ _ _)).trans (lift_event ..)

theorem physical_trace (h : LocalStep G r (lift R u) V) (pl : ∀ x, Plane b (u x)) (x : ℝ) :
    physical V (0,x) = u x := by
  simp [physical,raw_trace h,profile,decode_plane (pl x)]

theorem slope_eq (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (hz : |z.1| < r) : raw V z (v 2) = deriv R z.2 := by
  rw [stationary h hG _ (by simp [mask]) hz,lift_event,profile,encode_slot]

theorem restored (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (pl : ∀ x, Plane b (u x)) (hz : |z.1| < r) : Plane b (physical V z) := by
  have eq (i : Slot) (hi : i ≠ v 2) (hm : mask i = 0) :
      physical V z i = u z.2 i := by
    change decode (raw V z) i = _
    rw [decode_other _ hi,stationary h hG _ hm hz,lift_event,profile,encode,
      decode_plane (pl z.2)]
    simp [PiLp.add_apply,PiLp.smul_apply,axis,EuclideanSpace.single_apply,hi]
  have base := pl z.2
  exact ⟨(eq (mag 0) (by decide) (by simp [mask])).trans base.1,
    (eq S (by decide) (by simp [mask])).trans base.2.1,decode_slot _,
    (eq (mag 2) (by decide) (by simp [mask])).trans base.2.2.2⟩

def height (R : ℝ → ℝ) (q : PlaneEquations.Point) := q.1 + R q.2

def unshift (R : ℝ → ℝ) (p : PlaneEquations.Point) := (p.1-R p.2,p.2)

def field (R : ℝ → ℝ) (V : Cauchy.Field) := physical V ∘ unshift R

theorem translated (hR : ContDiff ℝ ∞ R) (q : PlaneEquations.Point) :
    DifferentiableAt ℝ (height R) q ∧ GraphTime.ds (height R) q = 1 ∧
      GraphTime.dx (height R) q = deriv R q.2 := by
  have d := ((hR.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt
    (𝕜 := ℝ) q hasFDerivAt_snd)
  have e := hasFDerivAt_fst.add d
  simp only [Function.comp_apply] at e
  refine ⟨e.differentiableAt,?_,?_⟩
  · unfold GraphTime.ds height
    rw [e.fderiv]
    simp
  · unfold GraphTime.dx height
    rw [e.fderiv]
    simp

@[simp] theorem shifted (R : ℝ → ℝ) (p : PlaneEquations.Point) :
    GraphTime.chart (height R) (unshift R p) = p := by
  simp [GraphTime.chart,height,unshift]

@[simp] theorem pullback (R : ℝ → ℝ) (V : Cauchy.Field) :
    field R V ∘ GraphTime.chart (height R) = physical V := by
  funext q
  simp [field,GraphTime.chart,height,unshift]

theorem field_smooth (h : LocalStep G r g V) (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (field R V) :=
  (physical_smooth h).comp ((contDiff_fst.sub (hR.comp contDiff_snd)).prodMk contDiff_snd)

theorem strip_open (hR : ContDiff ℝ ∞ R) (r : ℝ) :
    IsOpen {p : PlaneEquations.Point | |p.1 - R p.2| < r} :=
  isOpen_lt (continuous_fst.sub (hR.continuous.comp continuous_snd)).abs continuous_const

theorem physical_deriv (h : LocalStep G r g V) (q v : PlaneEquations.Point) :
    fderiv ℝ (physical V) q v = decode (fderiv ℝ (raw V) q v) := by
  rw [physical,fderiv_comp q decode.differentiableAt ((raw_smooth h).differentiable (by simp) q),
    decode.hasFDerivAt.fderiv]
  rfl

theorem graph_equation (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (hR : ContDiff ℝ ∞ R) (pl : ∀ x, Plane b (u x)) (hz : |z.1| < r) :
    GraphTime.equation (height R) (physical V) z = 0 := by
  have near : ∀ᶠ y in 𝓝 z, Plane b (physical V y) :=
    (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hz)).mono
      fun _ he => restored h hG pl he
  have tang (v : PlaneEquations.Point) : decode (fderiv ℝ (raw V) z v) ∈ tangent := by
    rw [← physical_deriv h]
    exact derivative_tangent ((physical_smooth h).differentiable (by simp) _) near _
  have eq := ((physical_iff (hG (raw_safe h hz)) (restored h hG pl hz)
    (tang (1,0)) (tang (0,1))).mp (raw_equation h hz)).2
  rw [GraphTime.equation,(translated hR z).2.1,(translated hR z).2.2,one_smul,
    physical_deriv h,physical_deriv h,← slope_eq h hG hz]
  exact eq

theorem field_equation (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (hR : ContDiff ℝ ∞ R) (pl : ∀ x, Plane b (u x)) (hz : |z.1 - R z.2| < r) :
    fderiv ℝ (field R V) z (1,0) =
      -MHD.longitudinal (field R V z) (fderiv ℝ (field R V) z (0,1)) := by
  have tr := translated hR (unshift R z)
  have eq := GraphTime.equation_iff tr.1
    ((field_smooth h hR).differentiable (by simp) _) (tr.2.1.trans_ne one_ne_zero)
  rw [shifted,pullback] at eq
  exact eq.mp (graph_equation h hG hR pl hz)

theorem field_solution (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (hR : ContDiff ℝ ∞ R) (pl : ∀ x, Plane b (u x)) (hz : |z.1 - R z.2| < r) :
    SolutionAt b (field R V) z := by
  have near (q : PlaneEquations.Point) (hq : |q.1 - R q.2| < r) :
      ∀ᶠ y in 𝓝 q, Plane b (field R V y) :=
    ((strip_open hR r).eventually_mem hq).mono fun y hy =>
      restored h hG pl (z := unshift R y) hy
  have reg := field_smooth h hR
  have hs := hG (raw_safe h (z := unshift R z) hz)
  refine ⟨(reg.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt,hs.1.1,near z hz,?_⟩
  filter_upwards [(strip_open hR r).eventually_mem (x := z) hz] with q hq
  have tangent := derivative_tangent (reg.differentiable (by simp) _) (near q hq)
  apply (reduced_iff (near q hq).self_of_nhds (tangent (1,0)) (tangent (0,1))).mp
  rw [field_equation h hG hR pl hq,neg_add_cancel]

/-- A physical solution on both sides of t = R(x), with prescribed trace
and range. The ambient smooth field is used only inside this open strip. -/
structure Solution (G : Set State) (R : ℝ → ℝ) (u : ℝ → State) (b r : ℝ)
    (U : PlaneEquations.Field) : Prop where
  smooth : ContDiff ℝ ∞ U
  trace : ∀ x, U (R x,x) = u x
  range : ∀ z, |z.1-R z.2| < r → encode (U z) (deriv R z.2) ∈ G
  state : ∀ z, |z.1-R z.2| < r → U z ∈ safe
  physical : ∀ z, |z.1-R z.2| < r → SolutionAt b U z

theorem decoded (h : LocalStep G r (lift R u) V) (hG : G ⊆ domain)
    (hR : ContDiff ℝ ∞ R) (pl : ∀ x, Plane b (u x)) :
    Solution G R u b r (field R V) := by
  refine ⟨field_smooth h hR,?_,?_,?_,fun _ hz => field_solution h hG hR pl hz⟩
  · intro x
    simpa [field,unshift] using physical_trace h pl x
  · intro z hz
    have e : raw V (unshift R z) (v 2) = deriv R z.2 := slope_eq h hG hz
    change encode (decode (raw V (unshift R z))) _ ∈ G
    rw [← e,encode_decode]
    exact raw_safe h hz
  · intro z hz
    exact (hG (raw_safe h (z := unshift R z) hz)).1

/-- The width of the physical restart strip depends on the uniform
input sets, reference profile and slice bound alone. -/
theorem uniform (ho : IsOpen G) (hG : G ⊆ domain) (hc : IsCompact H) (hH : H ⊆ G)
    (hf : ContDiff ℝ ∞ f) (flat : Flat f) (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ (R : ℝ → ℝ) (u : ℝ → State) (b : ℝ),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ u → (∀ x, Plane b (u x)) →
      SliceBound ax volume (f ∘ Cartesian.longitudinal 2) H (lift R u) 0 B →
      ∃ U, Solution G R u b r U := by
  obtain ⟨r,hr,solve⟩ := step ho hG hc hH hf flat hB
  refine ⟨r,hr,?_⟩
  intro R u b hR hu pl hb
  obtain ⟨V,hV⟩ := solve (lift R u) ((profile_smooth hR hu).comp
    (Cartesian.longitudinal 2).contDiff) (lift_periodic R u) hb
  exact ⟨_,decoded hV hG hR pl⟩

theorem Flat.compact (h : Flat f) (hf : Continuous f) : IsCompact (Set.range f) := by
  obtain ⟨d,hd⟩ := h
  let D := |d|+1
  have hD : 0 ≤ D := by unfold D; positivity
  have l : d ≤ D := by unfold D; linarith [le_abs_self d]
  have eq : Set.range f = f '' Icc (-D) D := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    rcases le_or_gt x (-D) with hl|hl
    · exact ⟨-D,left_mem_Icc.mpr (by linarith),
        hd _ _ (Or.inr ⟨neg_le_neg l,hl.trans (neg_le_neg l)⟩)⟩
    rcases le_or_gt D x with hr|hr
    · exact ⟨D,right_mem_Icc.mpr (by linarith),
        hd _ _ (Or.inl ⟨l,l.trans hr⟩)⟩
    · exact ⟨x,⟨hl.le,hr.le⟩,rfl⟩
  rw [eq]
  exact isCompact_Icc.image hf

theorem flat_profile (hu : Flat u) (hr : ∃ d, ∀ x, d ≤ |x| → deriv R x = 0) :
    Flat (profile R u) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨d,hd⟩ := hr
  refine ⟨max a d,fun x y h => ?_⟩
  have l := le_max_left a d
  have m := le_max_right a d
  have e : u x = u y := ha x y (by
    rcases h with h|h
    · exact Or.inl ⟨l.trans h.1,l.trans h.2⟩
    · exact Or.inr ⟨h.1.trans (neg_le_neg l),h.2.trans (neg_le_neg l)⟩)
  have hb : d ≤ |x| ∧ d ≤ |y| := by
    rcases h with h|h
    · exact ⟨m.trans (h.1.trans (le_abs_self _)),m.trans (h.2.trans (le_abs_self _))⟩
    · exact ⟨by linarith [h.1,neg_le_abs x],by linarith [h.2,neg_le_abs y]⟩
  rw [profile,profile,e,hd _ hb.1,hd _ hb.2]

/-- Restart from a single smooth spacelike graph. The free fields can be
arbitrary smooth data with constant tails in the physical state set. -/
theorem single (hR : ContDiff ℝ ∞ R) (hu : ContDiff ℝ ∞ u)
    (pl : ∀ x, Plane b (u x)) (hs : ∀ x, u x ∈ safe)
    (slope : ∀ x, |deriv R x| ≤ 1/2)
    (tail : Flat u) (flatR : ∃ d, ∀ x, d ≤ |x| → deriv R x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ U, Solution domain R u b r U := by
  have hf := profile_smooth hR hu
  have hf' := flat_profile tail flatR
  have sub : Set.range (profile R u) ⊆ domain := by
    rintro _ ⟨x,rfl⟩
    exact domain_encode (hs x) (pl x) (slope x)
  obtain ⟨r,hr,solve⟩ := uniform domain_open (Set.Subset.refl _) (hf'.compact hf.continuous)
    sub hf hf' (le_refl 0)
  refine ⟨r,hr,solve R u b hR hu pl ?_⟩
  refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩ <;> simp [lift,Cusp.Entry.spatialDensity]

end
end MHDFourCusp.MHD.GraphRestart

