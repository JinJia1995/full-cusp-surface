import MHDFourCusp.PlaneDevelopment

/-!
# Transverse invariance throughout the greatest plane development

An arbitrary transverse translation preserves the full Cauchy problem
for the plane datum. Translating a causal arc keeps its velocity, so the
translated development is again complete to the past. Greatestness
applied to both translations then identifies the domains and the fields.

Consequently the transverse derivatives vanish at every interior point,
including points beyond the constructed incoming graphs. This is the symmetry input for the transport
of the longitudinal magnetic component using only one derivative.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional.PlaneInvariant
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Set Filter
open scoped Topology ContDiff

variable {ε : ℝ} {p w : Space 2}

theorem vertical_eq (p : Space 2) (s : ℝ) :
    vertical p s = (s - time 2 p) • e none + p := by
  have h := event_coordinates p
  unfold event at h
  unfold vertical event
  conv => rhs; arg 2; rw [← h]
  simp only [sub_smul]
  abel

theorem vertical_add (ht : time 2 w = 0) (p : Space 2) (s : ℝ) :
    vertical (p+w) s = vertical p s + w := by
  rw [vertical_eq,vertical_eq,map_add,ht,add_zero,add_assoc]

theorem arc_add {B : MHD.State → Set (Space 2)} {U : Cauchy.Field}
    {γ : ℝ → Space 2} {a b : ℝ} (ht : time 2 w = 0)
    (h : Arc B (U ∘ (· + w)) γ a b) :
    Arc B U (fun t => γ t + w) a b := by
  refine ⟨h.cont.add continuousOn_const,?_,?_,?_⟩
  · intro s hs
    rw [map_add,ht,add_zero,h.time_eq s hs]
  · intro r s hr hrs hs
    have hd : deriv (fun t => γ t + w) = deriv γ := funext fun _ => deriv_add_const w
    rw [hd,add_sub_add_right_eq_sub]
    exact h.ac r s hr hrs hs
  · filter_upwards [h.speed] with s hs h'
    rw [deriv_add_const]
    exact hs h'

theorem complete_add {B : MHD.State → Set (Space 2)} {U : Cauchy.Field} {D : Set (Space 2)}
    (ht : time 2 w = 0) (h : CompletePast B U D) :
    CompletePast B (U ∘ (· + w)) ((· + w) ⁻¹' D) := by
  intro γ a b ha hab arc live
  obtain ⟨q,hq,hl⟩ := h ha hab (arc_add ht arc) live
  refine ⟨q-w,?_,?_⟩
  · change q-w+w ∈ D
    rwa [sub_add_cancel]
  · simpa only [add_sub_cancel_right] using hl.sub_const w

theorem translated_fderiv {U : Cauchy.Field} (hu : DifferentiableAt ℝ U (p+w)) :
    fderiv ℝ (U ∘ (· + w)) p = fderiv ℝ U (p+w) := by
  have hd : HasFDerivAt (fun z => z + w) (ContinuousLinearMap.id ℝ (Space 2)) p :=
    (hasFDerivAt_id _).add_const w
  rw [fderiv_comp p hu hd.differentiableAt,hd.fderiv,ContinuousLinearMap.comp_id]

/-- Pull back the entire development, including its causal completeness.
Here w is arbitrary subject to its two vanishing components. -/
def pull (d : Development (planeProblem ε)) (w : Space 2)
    (ht : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    Development (planeProblem ε) where
  dom := (· + w) ⁻¹' d.dom
  sol := d.sol ∘ (· + w)
  nonneg := by
    intro z hz
    have h : 0 ≤ time 2 (z+w) := d.nonneg hz
    rwa [map_add,ht,add_zero] at h
  relative := by
    have he : downstairs ((· + w) ⁻¹' d.dom) = (· + w) ⁻¹' downstairs d.dom := by
      ext z
      simp [downstairs,ht]
    rw [he]
    exact d.relative.preimage (continuous_id.add continuous_const)
  initial := by
    intro z hz
    exact d.initial (z+w) (by rw [map_add,hz,ht,zero_add])
  segment := by
    intro z hz s hs
    change vertical z s + w ∈ d.dom
    rw [← vertical_add ht]
    exact d.segment _ hz (by simpa [ht] using hs)
  periodic := by
    intro i z
    simp only [mem_preimage,add_right_comm z ((planeProblem ε).period i • _ ) w]
    exact d.periodic i (z+w)
  shift := by
    intro i z hz
    simp only [Function.comp_apply,add_right_comm z ((planeProblem ε).period i • _) w]
    exact d.shift i (z+w) hz
  safe := fun _ hz => d.safe hz
  trace := by
    intro z hz
    rw [Function.comp_apply,d.trace _ (by rw [map_add,hz,ht,zero_add])]
    change MHD.data ε (longitudinal 2 (z+w)) = MHD.data ε (longitudinal 2 z)
    rw [map_add,hx,add_zero]
  smooth := by
    intro z hz
    apply (d.smooth (z+w) hz).comp z (contDiffWithinAt_id.add contDiffWithinAt_const)
    intro q hq
    change 0 ≤ time 2 (q+w)
    rw [map_add,ht,add_zero]
    exact hq
  solves := by
    intro z hz hz'
    have htz : 0 < time 2 (z+w) := by rwa [map_add,ht,add_zero]
    have hd := ((d.smooth (z+w) hz).contDiffAt (world_nhds htz)).differentiableAt le_rfl
    rw [Cartesian.equation,translated_fderiv hd]
    exact d.solves _ hz htz
  complete := complete_add ht d.complete

variable {d : Development (planeProblem ε)}

/-- Domain invariance holds for every real transverse displacement. -/
theorem mem_add (hd : Greatest d) (ht : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    p + w ∈ d.dom ↔ p ∈ d.dom := by
  refine ⟨fun h => (hd (pull d w ht hx)).1 h,fun h => ?_⟩
  apply (hd (pull d (-w) (by simp [ht]) (by simp [hx]))).1
  change p + w + -w ∈ d.dom
  simpa using h

theorem sol_add (hd : Greatest d) (hp : p ∈ d.dom)
    (ht : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    d.sol (p+w) = d.sol p :=
  ((hd (pull d w ht hx)).2 ((mem_add hd ht hx).mpr hp)).symm

theorem mem_event (hd : Greatest d) (t x : ℝ) (y z : Y 2) :
    event t x y ∈ d.dom ↔ event t x z ∈ d.dom := by
  have ht : time 2 (event t x y - event t x z) = 0 := by simp
  have hx : longitudinal 2 (event t x y - event t x z) = 0 := by simp
  simpa only [add_sub_cancel] using mem_add (p := event t x z) hd ht hx

theorem sol_event (hd : Greatest d) {t x : ℝ} {z : Y 2}
    (hp : event t x z ∈ d.dom) (y : Y 2) :
    d.sol (event t x y) = d.sol (event t x z) := by
  have ht : time 2 (event t x y - event t x z) = 0 := by simp
  have hx : longitudinal 2 (event t x y - event t x z) = 0 := by simp
  simpa only [add_sub_cancel] using sol_add hd hp ht hx

theorem differentiable (hp : p ∈ d.dom) (ht : 0 < time 2 p) :
    DifferentiableAt ℝ d.sol p :=
  ((d.smooth p hp).contDiffAt (world_nhds ht)).differentiableAt le_rfl

/-- The whole physical derivative at a positive-time point is preserved
by the translation. -/
theorem jet_add (hd : Greatest d) (hp : p ∈ d.dom) (ht : 0 < time 2 p)
    (hw : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    fderiv ℝ d.sol (p+w) = fderiv ℝ d.sol p := by
  have he : d.sol ∘ (· + w) =ᶠ[𝓝 p] d.sol :=
    eventually_of_mem (d.nhds_of_pos hp ht) (fun _ hz => sol_add hd hz hw hx)
  have hf := differentiable ((mem_add hd hw hx).mpr hp) (by simpa [hw] using ht)
  exact (translated_fderiv hf).symm.trans he.fderiv_eq

/-- Use the physical one-sided jet at time zero. Every transverse line
through a live event stays in the development, including on this slice. -/
theorem derivativeWithin (hd : Greatest d) (hp : p ∈ d.dom)
    (hw : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    fderivWithin ℝ d.sol (world 2) p w = 0 := by
  let c : ℝ → Space 2 := fun s => p + s • w
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  have he : d.sol ∘ c = fun _ => d.sol p := by
    funext s
    exact sol_add hd hp (w := s • w) (by simp [hw]) (by simp [hx])
  have h0 : c 0 = p := by simp [c]
  have live : MapsTo c univ (world 2) :=
    fun s _ => d.nonneg ((mem_add hd (w := s • w) (by simp [hw]) (by simp [hx])).mpr hp)
  have hf : DifferentiableWithinAt ℝ d.sol (world 2) (c 0) :=
    h0.symm ▸ (d.smooth p hp).differentiableWithinAt le_rfl
  have h := (hf.hasFDerivWithinAt.comp_hasDerivWithinAt 0
    hc.hasDerivWithinAt live).hasDerivAt univ_mem
  rw [h0,he] at h
  exact h.unique (hasDerivAt_const _ _)

/-- Interior derivatives vanish in every vector tangent to the transverse
plane. This includes the portions of the greatest domain above local graphs. -/
theorem derivative (hd : Greatest d) (hp : p ∈ d.dom) (ht : 0 < time 2 p)
    (hw : time 2 w = 0) (hx : longitudinal 2 w = 0) :
    fderiv ℝ d.sol p w = 0 :=
  by simpa only [fderivWithin_of_mem_nhds (world_nhds ht)] using derivativeWithin hd hp hw hx

theorem transverse_zero (hd : Greatest d) (hp : p ∈ d.dom) (ht : 0 < time 2 p)
    (i : Fin 2) : MHD.Divergence.spatial d.sol p i.succ = 0 :=
  derivative hd hp ht (by simp [MHD.Divergence.dx,Cartesian.time,e])
    (by simp [MHD.Divergence.dx,Cartesian.longitudinal,e,Pi.single_apply])

/-- The first-order symmetry condition for the magnetic constraint. -/
theorem transverse (hd : Greatest d) :
    ∀ x ∈ d.dom, 0 < time 2 x → ∀ j : Fin 2, fderiv ℝ d.sol x (e (some j.succ)) = 0 :=
  fun _ hx ht => transverse_zero hd hx ht

end MHDFourCusp.Regional.PlaneInvariant
end
