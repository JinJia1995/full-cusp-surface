import MHDFourCusp.UnrestrictedSpacing
import MHDFourCusp.GraphRestart
import MHDFourCusp.PhysicalEndpoint

/-!
# Plane solutions in the full periodic Cauchy problem

The top of the domain depends only on the longitudinal coordinate. Hence
the only speed needed to control the distance to the top is the longitudinal
projection of the full MHD cone. It traps the projection of each past arc in
a compact plane cone. On that cone the image of the state is compact, so
all three components of the velocity are bounded along this particular arc.
This suffices to recover the endpoint in the periodic lift.

At a singular endpoint we restrict a putative continuation to one fixed
transverse coordinate. Agreement on the incoming open set gives agreement
of germs along the ray, contradicting the plane singularity criterion.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Filter Set MeasureTheory
open PlaneFlow (Point Below)
open scoped Topology ContDiff

/-- The time and longitudinal coordinates on the lift of the cylinder. -/
def planeProj : Space 2 →L[ℝ] Point := (time 2).prod (longitudinal 2)

def planeLift (U : PlaneRays.Profile) : Cauchy.Field := U ∘ planeProj

@[simp] theorem planeProj_event (t x : ℝ) (y : Y 2) :
    planeProj (event t x y) = (t,x) := by
  exact Prod.ext (time_event _ _ _) (long_event _ _ _)

@[simp] theorem planeLift_event (U : PlaneRays.Profile) (t x : ℝ) (y : Y 2) :
    planeLift U (event t x y) = U (t,x) := by simp [planeLift]

@[simp] theorem planeProj_time : planeProj (e none) = (1,0) := by
  simp [planeProj,Cartesian.time,Cartesian.longitudinal,e]

@[simp] theorem planeProj_long : planeProj (e (some 0)) = (0,1) := by
  simp [planeProj,Cartesian.time,Cartesian.longitudinal,e]

@[simp] theorem planeProj_trans (i : Fin 2) : planeProj (e (some i.succ)) = 0 := by
  simp [planeProj,Cartesian.time,Cartesian.longitudinal,e,Pi.single_apply]

@[simp] theorem planeProj_shift (i : Fin 2) (p : Space 2) :
    planeProj (Cauchy.shift i p) = planeProj p := by
  simp [Cauchy.shift]

variable {T : ℝ → ℝ} {U : PlaneRays.Profile} {ε : ℝ} {W : Set MHD.State}

@[simp] theorem plane_under (p : Space 2) :
    p ∈ Cauchy.under (fun x _ => T x) ↔ Below T (planeProj p) := Iff.rfl

theorem Regular.admissible (h : Regular T U ε) :
    Cauchy.Admissible (fun x _ => T x) := by
  refine ⟨fun x _ => h.datum.positive x,?_,?_⟩
  · intro i p
    exact congrArg (fun z : Point => T z.2) (planeProj_shift i p)
  · intro p q
    have hx : |longitudinal 2 p - longitudinal 2 q| ≤ dist p q := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist p q (some 0)
    exact (h.slope _ _).trans (by linarith [dist_nonneg (x := p) (y := q)])

theorem Regular.lift (h : Regular T U ε) (hs : ∀ z, Below T z → U z ∈ W) :
    Cauchy.Regular W (Cauchy.Native.unperturbed ε) (fun x _ => T x) (planeLift U) := by
  refine ⟨fun p hp => hs _ hp,?_,?_,?_,?_⟩
  · intro x y
    rw [planeLift_event]
    exact h.datum.initial _
  · intro i p _
    simp [planeLift]
  · intro p hp
    have hc := (h.smooth (planeProj p) hp).self_of_nhds
    exact ((hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp p
      planeProj.contDiff.contDiffAt).contDiffWithinAt
  · intro p hp _
    have hU := h.physical (planeProj p) hp
    apply (MHD.equations_iff hU.admissible.1 _ _).mp
    have hf : fderiv ℝ (planeLift U) p = (fderiv ℝ U (planeProj p)).comp planeProj := by
      rw [planeLift,fderiv_comp p hU.diff planeProj.differentiableAt,planeProj.fderiv]
    simp only [MHD.Divergence.dt,MHD.Divergence.spatial,MHD.Divergence.dx,hf,
      ContinuousLinearMap.comp_apply,planeProj_time,planeProj_long,planeProj_trans]
    simp [hU.ambient.self_of_nhds,planeLift]

/-- Bound the longitudinal component of every velocity in the convex
propagation cone, including the velocities not belonging to a simple wave. -/
theorem longitudinal_bound {g : Cauchy.Datum} {u : MHD.State}
    (hu : u ∈ MHD.Ω) (hv : |u (MHD.v 0)| + MHD.ConeSpeed.speed u ≤ 2) :
    ∀ w ∈ (Cauchy.problem W g).B u, |longitudinal 2 w| ≤ 2 := by
  have hc : Convex ℝ {w : Space 2 | |longitudinal 2 w| ≤ 2} := by
    simpa only [preimage,mem_Icc,abs_le] using
      (convex_Icc (𝕜 := ℝ) (-2:ℝ) 2).linear_preimage (longitudinal 2).toLinearMap
  change propagation (Cauchy.problem W g) MHD.metric u ⊆ {w | |longitudinal 2 w| ≤ 2}
  apply convexHull_min _ hc
  rintro _ ⟨z,hz,rfl⟩
  have hpos := MHD.metric_pos hu z hz
  have he : longitudinal 2 (ray (Cauchy.problem W g) MHD.metric u z) =
      fluxForm (Cauchy.problem W g) MHD.metric 0 u z z / MHD.metric u z z := by
    simp [Cartesian.longitudinal,ray,e,Finset.sum_apply,Pi.single_apply]
  rw [mem_setOf_eq,he,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,MHD.ConeSpeed.fluxForm_eq]
  exact (MHD.ConeSpeed.symbol_bound 0 hu z).trans (mul_le_mul_of_nonneg_right hv hpos.le)

/-- An incoming arc stays above the initial slice and inside the compact
plane cone of its upper endpoint after projection. -/
theorem projected_arc {B : MHD.State → Set (Space 2)} {F : Cauchy.Field}
    {γ : ℝ → Space 2} {a b : ℝ} (ha : 0 ≤ a) (hγ : Arc B F γ a b)
    (hs : ∀ t ∈ Ioc a b, ∀ w ∈ B (F (γ t)), |longitudinal 2 w| ≤ 2) :
    MapsTo (planeProj ∘ γ) (Ioc a b) (PlaneFlow.cone (planeProj (γ b))) := by
  intro r hr
  have avoid : ∀ᵐ t : ℝ, t ≠ b := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (μ := volume) b)
  have hd : ∀ᵐ t : ℝ, t ∈ uIoc r b → ‖longitudinal 2 (deriv γ t)‖ ≤ 2 := by
    rw [uIoc_of_le hr.2]
    filter_upwards [avoid,hγ.speed] with t ht hv hi
    have hit : t ∈ Ioo a b := ⟨hr.1.trans hi.1,lt_of_le_of_ne hi.2 ht⟩
    exact hs t ⟨hit.1,hit.2.le⟩ _ (hv hit)
  have hb := hγ.time_eq b (right_mem_Ioc.mpr (hr.1.trans_le hr.2))
  have ht := hγ.time_eq r hr
  constructor
  · change time 2 (γ r) ∈ Icc 0 (time 2 (γ b))
    rw [hb,ht]
    exact ⟨ha.trans hr.1.le,hr.2⟩
  · change |longitudinal 2 (γ r) - longitudinal 2 (γ b)| ≤
      2*(time 2 (γ b) - time 2 (γ r))
    obtain ⟨hi,he⟩ := hγ.ac _ _ hr.1 hr.2 le_rfl
    have hi' := intervalIntegral.norm_integral_le_of_norm_le_const_ae hd
    rw [(longitudinal 2).intervalIntegral_comp_comm hi,← he,map_sub,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr.2)] at hi'
    rw [ht,hb,abs_sub_comm]
    exact hi'

theorem Regular.complete (h : Regular T U ε) (ho : IsOpen W) (hp : W ⊆ MHD.Ω)
    (hs : ∀ z, Below T z → U z ∈ W)
    (hv : ∀ z, Below T z → |U z (MHD.v 0)| + MHD.ConeSpeed.speed (U z) ≤ 2) :
    CompletePast (Cauchy.problem W (Cauchy.Native.unperturbed ε)).B (planeLift U)
      (Cauchy.under (fun x _ => T x)) := by
  let P := Cauchy.problem W (Cauchy.Native.unperturbed ε)
  intro γ a b ha hab hγ hm
  let K := PlaneFlow.cone (planeProj (γ b))
  have hk : IsCompact K := PlaneFlow.compact_cone _
  have hb : Below T (planeProj (γ b)) := hm (right_mem_Ioc.mpr hab)
  have sub : K ⊆ {z | Below T z} := hb.cone_subset h.slope
  have inside : MapsTo (planeProj ∘ γ) (Ioc a b) K :=
    projected_arc ha hγ (fun t ht => longitudinal_bound (hp (hs _ (hm ht))) (hv _ (hm ht)))
  have compact : IsCompact (U '' K) :=
    hk.image_of_continuousOn (fun z hz => (h.physical _ (sub hz)).diff.continuousAt.continuousWithinAt)
  have safe : U '' K ⊆ P.Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact hs _ (sub hz)
  have sys : Branch.Symmetric P.A P.D MHD.metric P.Ω := MHD.symmetric_on ho hp
  obtain ⟨M,hM,hbound⟩ := fixed_speed sys compact safe
  have speeds : ∀ t ∈ Ioc a b, ∀ w ∈ P.B (planeLift U (γ t)), ‖w‖ ≤ M :=
    fun t ht _ hw => contains_propagation sys safe hM hbound (planeLift U (γ t))
      ⟨_,inside ht,rfl⟩ hw
  obtain ⟨p,hl,_⟩ := bounded_arc_limit hγ hab (zero_lt_one.trans_le hM) speeds
  have limit : planeProj p ∈ K := hk.isClosed.mem_of_tendsto
    (planeProj.continuous.continuousAt.tendsto.comp hl)
      (eventually_of_mem (Ioc_mem_nhdsGT hab) (fun _ ht => inside ht))
  exact ⟨p,sub limit,hl⟩

/-- A full physical development on an arbitrary open state domain.
The velocity bound is needed only along the given solution and only
in the longitudinal direction. -/
def Regular.developmentOn (h : Regular T U ε) (ho : IsOpen W) (hp : W ⊆ MHD.Ω)
    (hs : ∀ z, Below T z → U z ∈ W)
    (hv : ∀ z, Below T z → |U z (MHD.v 0)| + MHD.ConeSpeed.speed (U z) ≤ 2) :
    Development (Cauchy.problem W (Cauchy.Native.unperturbed ε)) where
  dom := Cauchy.under (fun x _ => T x)
  sol := planeLift U
  nonneg := fun _ h' => h'.1
  relative := h.admissible.relative
  initial := by
    intro p ht
    exact ⟨ht.ge,ht.trans_lt (h.datum.positive _)⟩
  segment := by
    intro p h' s h₁
    simp only [Cauchy.under,mem_setOf_eq,Cauchy.top,vertical,time_event,long_event]
    exact ⟨h₁.1,h₁.2.trans_lt h'.2⟩
  periodic := by
    intro i p
    change Cauchy.shift i p ∈ Cauchy.under (fun x _ => T x) ↔ _
    simp only [plane_under,planeProj_shift]
  shift := (h.lift hs).periodic
  safe := (h.lift hs).safe
  trace := by
    intro p ht
    change U (time 2 p,longitudinal 2 p) = _
    rw [ht]
    exact h.datum.initial _
  smooth := (h.lift hs).smooth
  solves := fun p h' ht => (MHD.equations_iff (hp ((h.lift hs).safe h'))
    (fderiv ℝ (planeLift U) p MHD.Divergence.dt) (MHD.Divergence.spatial (planeLift U) p)).mpr
    ((h.lift hs).physical p h' ht)
  complete := h.complete ho hp hs hv

theorem safe_pressure : MHD.GraphRestart.safe ⊆ MHD.Ω := fun _ h => h.1.1

abbrev planeProblem (ε : ℝ) :=
  Cauchy.problem MHD.Ω (Cauchy.Native.unperturbed ε)

/-- The speed bound is imposed only on the constructed plane region.
The ambient Cauchy problem allows all positive-pressure states. -/
def Regular.development (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe) :
    Development (planeProblem ε) :=
  h.developmentOn MHD.domain_open (Subset.refl _) (fun z hz => safe_pressure (hs z hz))
    (fun z hz => (hs z hz).2.le.trans (by norm_num))

@[simp] theorem Regular.development_dom (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe) :
    (h.development hs).dom = Cauchy.under (fun x _ => T x) := rfl

@[simp] theorem Regular.development_sol (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe) :
    (h.development hs).sol = planeLift U := rfl

variable {X : MHD.PlaneEquations.Scalar} {a t x : ℝ}

def embed (y : Y 2) (z : Point) : Space 2 := event z.1 z.2 y

theorem embed_smooth (y : Y 2) : ContDiff ℝ 1 (embed y) :=
  ((contDiff_fst.smul contDiff_const).add
    (contDiff_snd.smul contDiff_const)).add contDiff_const

@[simp] theorem planeLift_embed (y : Y 2) (z : Point) :
    planeLift U (embed y z) = U z := by simp [embed]

@[simp] theorem embed_under (y : Y 2) (z : Point) :
    embed y z ∈ Cauchy.under (fun x _ => T x) ↔ Below T z := by simp [embed]

/-- Only the final part of the incoming trajectory needs to lie below
the graph. In particular there is no hypothesis about the label away
from the endpoint. -/
def Incoming (T : ℝ → ℝ) (X : MHD.PlaneEquations.Scalar) (a t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[<] t, Below T (Interaction.graph X (s,a))

theorem Incoming.positive (hi : Incoming T X a t) : 0 < t := by
  obtain ⟨s,hs,hs'⟩ := (hi.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact lt_of_le_of_lt (show 0 ≤ s from hs.1) hs'

/-- Every development agreeing with the incoming one on the intersection
must omit the endpoint. This gives exclusion even before taking a union. -/
theorem exclude_of_agree {P : FullBoundary.Problem 2 MHD.State}
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t)
    (d f : Development P) (he : EqOn d.sol f.sol (d.dom ∩ f.dom))
    (hf : f.dom = Cauchy.under (fun x _ => T x)) (hu : f.sol = planeLift U)
    (y : Y 2) : event t x y ∉ d.dom := by
  intro hmem
  have ht : 0 < time 2 (event t x y) := by simpa using hi.positive
  have hc := (d.smooth _ hmem).contDiffAt (world_nhds ht)
  have hm : ∀ᶠ s in 𝓝[<] t, embed y (Interaction.graph X (s,a)) ∈ d.dom :=
    (((embed_smooth y).continuous.tendsto (t,x)).comp hsing.1).eventually
      (eventually_mem_set.mpr (d.nhds_of_pos hmem ht))
  refine hsing.2 ⟨d.sol ∘ embed y, hc.comp (t,x) (embed_smooth y).contDiffAt,?_⟩
  filter_upwards [hi,hm,Ioo_mem_nhdsLT hi.positive] with s hs hd hp
  let p := embed y (Interaction.graph X (s,a))
  have hpos : 0 < time 2 p := by simpa [p,embed,Interaction.graph] using hp.1
  have hmem' : p ∈ f.dom := hf.symm ▸ (embed_under _ _).mpr hs
  have hn : d.dom ∩ f.dom ∈ 𝓝 p :=
    inter_mem (d.nhds_of_pos hd hpos) (f.nhds_of_pos hmem' hpos)
  filter_upwards [((embed_smooth y).continuous.tendsto _).eventually
    (eventually_mem_set.mpr hn)] with z hz
  exact (he hz).trans (by rw [hu,planeLift_embed])

theorem frontier_of_lift {P : FullBoundary.Problem 2 MHD.State}
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t)
    (f : Development P) (hf : f.dom = Cauchy.under (fun x _ => T x))
    (hu : f.sol = planeLift U) (d : Development P) (hd : Greatest d)
    (y : Y 2) : event t x y ∈ frontier d.dom ∧ event t x y ∉ d.dom := by
  have hout := exclude_of_agree hsing hi d f
    (fun _ hz => (hd f).2 hz.2) hf hu y
  have hlim := ((embed_smooth y).continuous.tendsto (t,x)).comp hsing.1
  refine ⟨⟨mem_closure_of_tendsto hlim ?_,fun h => hout (interior_subset h)⟩,hout⟩
  filter_upwards [hi] with s hs
  apply (hd f).1
  rw [hf]
  exact (embed_under _ _).mpr hs

theorem Regular.excluded (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe)
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t)
    (d : Development (planeProblem ε)) (y : Y 2) : event t x y ∉ d.dom :=
  exclude_of_agree hsing hi d (h.development hs)
    (Cauchy.compatible MHD.domain_open (Subset.refl _) _ _) rfl rfl y

theorem Regular.on_frontier (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe)
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t)
    (d : Development (planeProblem ε)) (hd : Greatest d)
    (y : Y 2) : event t x y ∈ frontier d.dom ∧ event t x y ∉ d.dom :=
  frontier_of_lift hsing hi (h.development hs) rfl rfl d hd y

/-- The singularity fixes the original roof at the longitudinal point
without an a priori equality between that roof and the endpoint time. -/
theorem Regular.top_eq (h : Regular T U ε)
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t) :
    T x = t := by
  have hc : Continuous T := by
    have hh : Continuous (fun x : ℝ => Cauchy.top (fun x _ => T x) (event 0 x 0)) :=
      h.admissible.continuous.comp (continuous_event continuous_const continuous_id continuous_const)
    simpa [Cauchy.top] using hh
  have ht : t ≤ T x :=
    le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hsing.1)
      (((hc.comp continuous_snd).tendsto _).comp hsing.1)
        (hi.mono fun _ h' => h'.2.le)
  refine le_antisymm (le_of_not_gt ?_) ht
  intro hlt
  have hu := (h.physical (t,x) ⟨hi.positive.le,hlt⟩).smooth
  exact hsing.2 ⟨U,hu.of_le (by decide),Eventually.of_forall (fun _ => EventuallyEq.rfl)⟩

/-- The entire vertical section through the singularity is determined. -/
theorem Regular.section_iff (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe)
    (hsing : MHD.PlaneEndpoint.Singular U X a t x) (hi : Incoming T X a t)
    (d : Development (planeProblem ε)) (hd : Greatest d)
    (y : Y 2) (s : ℝ) : event s x y ∈ d.dom ↔ s ∈ Ico 0 t := by
  constructor
  · intro hm
    have h₀ : 0 ≤ time 2 (event s x y) := d.nonneg hm
    rw [time_event] at h₀
    refine ⟨h₀,lt_of_not_ge ?_⟩
    intro hts
    have hv := d.segment _ hm (show t ∈ Icc 0 (time 2 (event s x y)) from
      ⟨hi.positive.le,by simpa using hts⟩)
    exact h.excluded hs hsing hi d y (by simpa [vertical] using hv)
  · intro hst
    apply (hd (h.development hs)).1
    rw [h.development_dom,plane_under,planeProj_event]
    exact ⟨hst.1,hst.2.trans_eq (h.top_eq hsing hi).symm⟩

/-- At positive times the complete first derivative is the projected
derivative. In particular both transverse derivatives vanish there. -/
theorem Regular.fderiv_eq (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe)
    (d : Development (planeProblem ε)) (hd : Greatest d)
    {p : Space 2} (hp : Below T (planeProj p)) (ht : 0 < time 2 p) :
    fderiv ℝ d.sol p = (fderiv ℝ U (planeProj p)).comp planeProj := by
  let f := h.development hs
  have he : d.sol =ᶠ[𝓝 p] planeLift U :=
    eventually_of_mem (f.nhds_of_pos hp ht) (fun _ h' => (hd f).2 h')
  rw [he.fderiv_eq,planeLift,fderiv_comp p (h.physical _ hp).diff
    planeProj.differentiableAt,planeProj.fderiv]

/-- Every transverse copy has the same coefficient in the physical
longitudinal derivative, with the same time normalization. -/
theorem Regular.rate (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe)
    (hi : Incoming T X a t) {c : MHD.State}
    (hc : Tendsto (fun s => (t-s) • fderiv ℝ U (Interaction.graph X (s,a)) (0,1))
      (𝓝[<] t) (𝓝 c)) (d : Development (planeProblem ε)) (hd : Greatest d)
    (y : Y 2) :
    Tendsto (fun s => (t-s) • fderiv ℝ d.sol (event s (X (s,a)) y) (e (some 0)))
      (𝓝[<] t) (𝓝 c) := by
  refine hc.congr' ?_
  filter_upwards [hi,Ioo_mem_nhdsLT hi.positive] with s hs' ht
  have hp : Below T (planeProj (event s (X (s,a)) y)) := by
    rw [planeProj_event]
    exact hs'
  rw [h.fderiv_eq hs d hd hp (by simpa using ht.1),ContinuousLinearMap.comp_apply,
    planeProj_long,planeProj_event]
  rfl

/-- The witness is chosen before the family, label or endpoint. -/
theorem Regular.maximal (h : Regular T U ε)
    (hs : ∀ z, Below T z → U z ∈ MHD.GraphRestart.safe) :
    ∃ d : Development (planeProblem ε), Greatest d ∧ d.dom = unionDom (planeProblem ε) ∧
      Cauchy.under (fun x _ => T x) ⊆ d.dom ∧
      EqOn d.sol (planeLift U) (Cauchy.under (fun x _ => T x)) ∧
      ∀ X a t x, MHD.PlaneEndpoint.Singular U X a t x → Incoming T X a t →
        ∀ y, event t x y ∈ frontier d.dom ∧ event t x y ∉ d.dom ∧
          ∀ s, event s x y ∈ d.dom ↔ s ∈ Ico 0 t := by
  obtain ⟨d,hd,he,_⟩ :=
    Cauchy.maximal MHD.domain_open (Subset.refl _) (h.development hs)
  exact ⟨d,hd,he,(hd (h.development hs)).1,(hd (h.development hs)).2,
    fun _ _ _ _ hsing hi y => ⟨(h.on_frontier hs hsing hi d hd y).1,
      h.excluded hs hsing hi d y,h.section_iff hs hsing hi d hd y⟩⟩

end MHDFourCusp.Regional
end
