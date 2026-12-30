import MHDFourCusp.Divergence
import MHDFourCusp.ConeSpeed

/-!
# Material paths in the full MHD development

We first use a pure entropy variation to identify the material velocity
as an actual velocity of the physical cone. Restricting each velocity
set to this single vector preserves past completeness. The compactness
of the past for the restricted velocity gives a material path all the
way to the initial surface. Its almost-everywhere equation is upgraded
to a classical ODE at every interior time.

The final step propagates the magnetic constraint without extending
the solution to negative times.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD.MaterialPath

open Cusp Cusp.FullBoundary Cusp.Cartesian Filter Set Topology MeasureTheory
open Divergence
noncomputable section

variable {W : Set State} {g : Cauchy.Datum}

/-- No variation in pressure, velocity or magnetic induction. -/
def entropyColumn : State := primitive 0 (fun _ => 0) (fun _ => 0) 1

theorem entropy_ne : entropyColumn ≠ 0 := by
  intro h
  have he := congrArg (fun z : State => z S) h
  exact one_ne_zero he

theorem entropy_energy (u : State) : metric u entropyColumn entropyColumn = 1 := by
  simp [metric_blocks, entropyColumn]

theorem entropy_flux (u : State) (j : Fin 3) :
    metric u (symbol j u entropyColumn) entropyColumn = u (v j) := by
  rw [metric_blocks]
  simp [entropyColumn, symbol_apply, coupling_entropy]

theorem entropy_ray (W : Set State) (g : Cauchy.Datum) (u : State) :
    ray (Cauchy.problem W g) metric u entropyColumn = flow u := by
  unfold ray
  simp only [ConeSpeed.fluxForm_eq, entropy_energy, entropy_flux, div_one]
  rfl

theorem flow_mem (W : Set State) (g : Cauchy.Datum) (u : State) :
    flow u ∈ (Cauchy.problem W g).B u := by
  rw [← entropy_ray W g u]
  exact ray_mem metric u (Cauchy.cone u).ge entropy_ne

/-- The singleton problem changes only the class of causal paths.
The differential system, field, range and Cauchy datum stay fixed. -/
def materialProblem (W : Set State) (g : Cauchy.Datum) : FullBoundary.Problem 2 State :=
  {Cauchy.problem W g with B := fun u => {flow u}}

def restrict (d : Development (Cauchy.problem W g)) :
    Development (materialProblem W g) where
  dom := d.dom
  sol := d.sol
  nonneg := d.nonneg
  relative := d.relative
  initial := d.initial
  segment := d.segment
  periodic := d.periodic
  shift := d.shift
  safe := d.safe
  trace := d.trace
  smooth := d.smooth
  solves := d.solves
  complete := by
    intro γ a b ha hab arc live
    apply d.complete ha hab _ live
    refine ⟨arc.cont, arc.time_eq, arc.ac, ?_⟩
    filter_upwards [arc.speed] with t ht hit
    have he : deriv γ t = flow (d.sol (γ t)) := ht hit
    rw [he]
    exact flow_mem W g _

def velocity : State →L[ℝ] Divergence.Point :=
  ∑ j : Fin 3, (coord (v j)).smulRight (dx j)

theorem flow_eq (u : State) : flow u = dt + velocity u := by
  simp only [flow, velocity, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, coord_apply]

theorem flow_smooth : ContDiff ℝ 1 flow := by
  rw [funext flow_eq]
  exact contDiff_const.add velocity.contDiff

theorem material_regular (W : Set State) (g : Cauchy.Datum) :
    RegularVelocity (materialProblem W g) where
  compact := fun _ _ => isCompact_singleton
  convex := fun _ _ => convex_singleton _
  time_eq := by
    intro u _ w hw
    rw [show w = flow u from hw]
    exact flow_time u
  regular := by
    intro K cp _
    obtain ⟨C, hC⟩ := cp.exists_bound_of_continuousOn flow_smooth.continuous.continuousOn
    refine ⟨max 1 (max C ‖velocity‖), le_max_left _ _, ?_, ?_⟩
    · intro u hu w hw
      rw [show w = flow u from hw]
      exact (hC u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro u _ z _ w hw
      refine ⟨flow z, rfl, ?_⟩
      rw [show w = flow u from hw, flow_eq, flow_eq, dist_add_left,
        dist_eq_norm, ← map_sub, dist_eq_norm]
      exact (velocity.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

/-- A point of least time in the restricted past must lie on the initial
slice. Otherwise the autonomous fluid ODE gives a shorter backward step. -/
theorem origin (d : Development (Cauchy.problem W g)) {x : Space 2} (hx : x ∈ d.dom) :
    ∃ y ∈ past (materialProblem W g).B d.sol x, time 2 y = 0 := by
  let K := past (materialProblem W g).B d.sol x
  have cp : IsCompact K := past_compact (material_regular W g) (restrict d) x hx
  have inside : K ⊆ d.dom := (restrict d).contains_past hx
  obtain ⟨y,hy,first⟩ := cp.exists_isMinOn ⟨x,self_past _ _ _⟩ (time 2).continuous.continuousOn
  refine ⟨y,hy,?_⟩
  have ht : 0 ≤ time 2 y := d.nonneg (inside hy)
  by_contra hn
  have ht' := ht.lt_of_ne (Ne.symm hn)
  have hf := flow_smooth.contDiffAt.comp y ((d.smooth y (inside hy)).contDiffAt (world_nhds ht'))
  have legal : ∀ᶠ q in 𝓝 y, (flow ∘ d.sol) q ∈ (materialProblem W g).B (d.sol q) ∧
      time 2 ((flow ∘ d.sol) q) = 1 :=
    Eventually.of_forall fun q => ⟨rfl, flow_time _⟩
  obtain ⟨γ,_,_,step⟩ := flow_past ht' hf legal
  obtain ⟨r,hr,hγ,clock⟩ := (Eventually.and (Ioo_mem_nhdsGT ht') step).exists
  obtain ⟨L,_,bound,_⟩ := (material_regular W g).region (restrict d) K cp inside
  have hy' : γ r ∈ K := past_trans bound hγ hy
  have hle : time 2 y ≤ time 2 (γ r) := first hy'
  exact (not_lt_of_ge hle) (clock.trans_lt (sub_lt_self _ hr.1))

/-- An absolutely continuous path with the singleton velocity almost
everywhere solves the ODE classically at each interior point. -/
theorem arc_derivative (d : Development (Cauchy.problem W g))
    {γ : ℝ → Space 2} {T : ℝ} (arc : Arc (materialProblem W g).B d.sol γ 0 T)
    (live : MapsTo γ (Icc 0 T) d.dom) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt γ (flow (d.sol (γ t))) t := by
  let F := fun s => flow (d.sol (γ s))
  have hc : ContinuousOn F (Ioo 0 T) := flow_smooth.continuous.comp_continuousOn
    (d.cont.comp (arc.cont.mono Ioo_subset_Ioc_self) (live.mono_left Ioo_subset_Icc_self))
  obtain ⟨r,hr,hrt⟩ := exists_between ht.1
  have hsub : uIcc r t ⊆ Ioo 0 T := by
    rw [uIcc_of_le hrt.le]
    exact Icc_subset_Ioo hr ht.2
  have hI : IntervalIntegrable F volume r t := (hc.mono hsub).intervalIntegrable
  have hd := intervalIntegral.integral_hasDerivAt_right hI
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hd.const_add (γ r)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrt ht.2] with s hs
  have eq : (∫ y in r..s, deriv γ y) = ∫ y in r..s, F y := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [arc.speed] with y hy hys
    rw [uIoc_of_le hs.1.le] at hys
    exact hy ⟨hr.trans hys.1, hys.2.trans_lt hs.2⟩
  have he := (arc.ac r s hr hs.1.le hs.2.le).2
  rw [eq] at he
  exact (add_sub_cancel _ _).symm.trans (congrArg (γ r + ·) he)

structure Path (d : Development (Cauchy.problem W g)) (x : Space 2)
    (γ : ℝ → Space 2) : Prop where
  stop : γ (time 2 x) = x
  live : MapsTo γ (Icc 0 (time 2 x)) d.dom
  cont : ContinuousOn γ (Icc 0 (time 2 x))
  clock : ∀ t ∈ Icc 0 (time 2 x), time 2 (γ t) = t
  ode : ∀ t ∈ Ioo 0 (time 2 x), HasDerivAt γ (flow (d.sol (γ t))) t

/-- A path goes from the original Cauchy surface to any point of any
development, with no assumption of a complete horizontal time slab. -/
theorem exists_path (d : Development (Cauchy.problem W g)) {x : Space 2} (hx : x ∈ d.dom) :
    ∃ γ, Path d x γ := by
  obtain ⟨y,hy,hy₀⟩ := origin d hx
  rcases hy with rfl | ⟨γ,a,ha,hab,base,stop,ta,cc,arc⟩
  · refine ⟨fun _ => y, rfl, fun _ _ => hx, continuousOn_const, ?_, ?_⟩
    · intro t ht
      exact le_antisymm (hy₀.le.trans ht.1) ht.2
    · intro t ht
      exact ((not_lt_of_ge hy₀.le) (ht.1.trans ht.2)).elim
  have ha₀ : a = 0 := ta.symm.trans ((congrArg (time 2) base).trans hy₀)
  subst a
  have live : MapsTo γ (Icc 0 (time 2 x)) d.dom :=
    cannot_exit d.relative (restrict d).complete le_rfl arc cc ta
      (stop.symm ▸ hx) (fun _ _ _ => rfl)
  refine ⟨γ,stop,live,cc,?_,fun _ ht => arc_derivative d arc live ht⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | lt
  · exact ta
  · exact arc.time_eq _ ⟨lt,ht.2⟩

/-- Use the jet from nonnegative times on the initial slice. The value
of d.sol at negative times is immaterial. -/
def physicalDiv (d : Development (Cauchy.problem W g)) (x : Space 2) : ℝ :=
  magneticTrace (fderivWithin ℝ d.sol (world 2) x)

theorem world_unique : UniqueDiffOn ℝ (world 2) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb _
    change 0 ≤ time 2 _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · refine ⟨dt, mem_interior_iff_mem_nhds.mpr (world_nhds ?_)⟩
    change 0 < dt none
    simp [dt, Cusp.Cartesian.e]

variable (d : Development (Cauchy.problem W g))

theorem physicalDiv_cont : ContinuousOn (physicalDiv d) d.dom := by
  intro x hx
  have h := ((d.smooth x hx).fderivWithin_right (m := 0) world_unique (by decide)
    (d.nonneg hx)).continuousWithinAt
  exact magneticTrace.continuous.continuousAt.comp_continuousWithinAt (h.mono d.nonneg)

theorem physicalDiv_eq {x : Space 2} (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    physicalDiv d x = divB d.sol x := by
  rw [physicalDiv, fderivWithin_of_mem_nhds (world_nhds ht)]
  exact magneticTrace_eq (((d.smooth _ hx).contDiffAt (world_nhds ht)).differentiableAt le_rfl)

/-- The datum viewed as a function of the three spatial coordinates. -/
def datum (g : Cauchy.Datum) : Strip.Point 2 → State :=
  Cauchy.lift g ∘ Cartesian.spatial 2

theorem trace_datum : d.sol ∘ Cartesian.spatial 2 = datum g := by
  funext x
  exact d.trace _ (show time 2 (Cartesian.spatial 2 x) = 0 from rfl)

theorem datum_derivative (x : Strip.Point 2) :
    HasFDerivAt (datum g) ((fderivWithin ℝ d.sol (world 2) (Cartesian.spatial 2 x)).comp
      (Cartesian.spatial 2)) x := by
  have h₀ : time 2 (Cartesian.spatial 2 x) = 0 := rfl
  have hJ := ((d.smooth _ (d.initial _ h₀)).differentiableWithinAt le_rfl).hasFDerivWithinAt
  have hw : MapsTo (Cartesian.spatial 2) univ (world 2) :=
    fun _ _ => show 0 ≤ time 2 _ from le_rfl
  have hd := (hJ.comp x (Cartesian.spatial 2).hasFDerivAt.hasFDerivWithinAt hw).hasFDerivAt
    univ_mem
  rw [trace_datum d] at hd
  exact hd

theorem initial_div (x : Strip.Point 2) :
    physicalDiv d (Cartesian.spatial 2 x) = datumDiv (datum g) x := by
  rw [physicalDiv, magneticTrace, ContinuousLinearMap.sum_apply,
    datumDiv, (datum_derivative d x).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Cartesian.spatial_single]
  rfl

theorem initial_at {x : Space 2} (hx : time 2 x = 0) :
    physicalDiv d x = datumDiv (datum g) (position x) := by
  have he : Cartesian.spatial 2 (position x) = x := by
    funext i
    cases i with
    | none => exact hx.symm
    | some _ => rfl
  exact (congrArg (physicalDiv d) he.symm).trans (initial_div d _)

/-- The ambient equation of the development is precisely the MHD
evolution equation required to differentiate induction. -/
theorem solves_near (hw : W ⊆ Ω) {x : Space 2} (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    ∀ᶠ y in 𝓝 x, SolvesAt d.sol y := by
  filter_upwards [d.nhds_of_pos hx ht, (time 2).continuous.continuousAt.eventually
    (lt_mem_nhds ht)] with y hy hty
  refine ⟨hw (d.safe hy), ?_⟩
  rw [residual_split]
  exact d.solves _ hy hty

/-- The MHD invariant is continuous on the closed material path even
if only the one-sided derivative is defined at the initial slice. -/
def quantity (d : Development (Cauchy.problem W g)) (x : Space 2) : ℝ :=
  physicalDiv d x * (d.sol x p) ^ (-3 / 5 : ℝ)

theorem quantity_cont (hw : W ⊆ Ω) : ContinuousOn (quantity d) d.dom := by
  have hP : ContinuousOn (fun z => d.sol z p) d.dom :=
    (coord p).continuous.comp_continuousOn d.cont
  exact (physicalDiv_cont d).mul (hP.rpow_const fun _ hz =>
    Or.inl (show 0 < d.sol _ p from hw (d.safe hz)).ne')

/-- C² is required only at positive times. The development already has
C¹ regularity from the future side of the initial slice. -/
def InteriorC2 (d : Development (Cauchy.problem W g)) : Prop :=
  ∀ x ∈ d.dom, 0 < time 2 x → ContDiffAt ℝ 2 d.sol x

theorem quantity_derivative (hw : W ⊆ Ω) (h₂ : InteriorC2 d)
    {x : Space 2} {γ : ℝ → Space 2} (hγ : Path d x γ)
    {s : ℝ} (hs : s ∈ Ioo 0 (time 2 x)) :
    HasDerivAt (quantity d ∘ γ) 0 s := by
  have mem := hγ.live (Ioo_subset_Icc_self hs)
  have tm : 0 < time 2 (γ s) := by rw [hγ.clock _ (Ioo_subset_Icc_self hs)]; exact hs.1
  have h := invariant_along (h₂ _ mem tm) (solves_near d hw mem tm) (hγ.ode _ hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  have ht' := Ioo_subset_Icc_self ht
  have tp : 0 < time 2 (γ t) := by rw [hγ.clock t ht']; exact ht.1
  simp only [Function.comp_apply, quantity, physicalDiv_eq d (hγ.live ht') tp, invariant]

theorem invariant_from_datum (hw : W ⊆ Ω) (h₂ : InteriorC2 d)
    {x : Space 2} (hx : x ∈ d.dom) {γ : ℝ → Space 2} (hγ : Path d x γ) :
    quantity d x = datumDiv (datum g) (position (γ 0)) * (d.sol (γ 0) p) ^ (-3 / 5 : ℝ) := by
  have hT : 0 ≤ time 2 x := d.nonneg hx
  have base := hγ.clock 0 (left_mem_Icc.mpr hT)
  have coeff : quantity d x = quantity d (γ 0) := by
    rcases hT.eq_or_lt with he | ht
    · rw [he, hγ.stop]
    have hc := (quantity_cont d hw).comp hγ.cont hγ.live
    obtain ⟨s,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) ht hc
      (fun _ hs => quantity_derivative d hw h₂ hγ hs)
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr ht.ne'))
    simpa only [Function.comp_apply, hγ.stop] using he
  rw [coeff, quantity, initial_at d base]

/-- For every point in a classical development, the induction constraint
is forced by the Cauchy datum. This includes points reached after the
first loss of an entire classical time slice. -/
theorem constraint (hw : W ⊆ Ω) (h₂ : InteriorC2 d)
    (h₀ : ∀ z, datumDiv (datum g) z = 0) :
    ∀ x ∈ d.dom, physicalDiv d x = 0 := by
  intro x hx
  obtain ⟨γ,hγ⟩ := exists_path d hx
  have h := invariant_from_datum d hw h₂ hx hγ
  rw [h₀, zero_mul, quantity] at h
  exact (mul_eq_zero.mp h).resolve_right
    (Real.rpow_pos_of_pos (show 0 < d.sol x p from hw (d.safe hx)) _).ne'

theorem divB_zero (hw : W ⊆ Ω) (h₂ : InteriorC2 d) (h₀ : ∀ z, datumDiv (datum g) z = 0)
    {x : Space 2} (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    divB d.sol x = 0 :=
  (physicalDiv_eq d hx ht).symm.trans (constraint d hw h₂ h₀ x hx)

/-- The central plane profile has constant induction. Consequently the
only compatibility condition at the initial time concerns the perturbation.
The existence of the development already gives differentiability of the
entire datum on the slice. -/
theorem initial_divergence_eq {ε : ℝ} {ξ : Cauchy.Datum}
    (d₀ : Development (Cauchy.problem W (Cauchy.initial ε ξ))) (x : Strip.Point 2) :
    datumDiv (datum (Cauchy.initial ε ξ)) x = datumDiv (datum ξ) x := by
  have h := (datum_derivative d₀ x).differentiableAt
  have hc : DifferentiableAt ℝ (fun y : Strip.Point 2 => data ε (y 0)) x :=
    (data_hasDerivAt ε (x 0)).differentiableAt.comp (f := fun y : Strip.Point 2 => y 0) (g := data ε) x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).differentiableAt
  have hξ : DifferentiableAt ℝ (datum ξ) x := by
    have he : datum ξ = fun y => datum (Cauchy.initial ε ξ) y - data ε (y 0) := by
      funext y
      change datum ξ y = data ε (y 0) + datum ξ y - data ε (y 0)
      rw [add_sub_cancel_left]
    rw [he]
    exact h.sub hc
  unfold datumDiv
  apply Finset.sum_congr rfl
  intro i _
  have he : coord (mag i) ∘ datum (Cauchy.initial ε ξ) =
      fun y => rest (mag i) + (coord (mag i) ∘ datum ξ) y := by
    funext y
    change (data ε (y 0) + datum ξ y) (mag i) = rest (mag i) + datum ξ y (mag i)
    rw [PiLp.add_apply, (data_components ε (y 0)).2.2.1]
  have he' := congrArg (fun f : Strip.Point 2 → ℝ => fderiv ℝ f x) he
  dsimp only at he'
  rw [((coord (mag i)).hasFDerivAt.comp x h.hasFDerivAt).fderiv,
    (((coord (mag i)).hasFDerivAt.comp x hξ.hasFDerivAt).const_add _).fderiv] at he'
  exact DFunLike.congr_fun he' (Pi.single i 1)

theorem constraint_from_perturbation {ε : ℝ} {ξ : Cauchy.Datum}
    (d₀ : Development (Cauchy.problem W (Cauchy.initial ε ξ)))
    (hw : W ⊆ Ω) (h₂ : InteriorC2 d₀) (hξ : ∀ z, datumDiv (datum ξ) z = 0) :
    ∀ x ∈ d₀.dom, physicalDiv d₀ x = 0 :=
  constraint d₀ hw h₂ (fun z => (initial_divergence_eq d₀ z).trans (hξ z))

/-- The domains of smooth approximations may vary. Pointwise convergence
of the first jets on eventually common points suffices. No convergence
of the material paths is required. -/
theorem constraint_of_limit {G : ℕ → Cauchy.Datum}
    (ds : ∀ n, Development (Cauchy.problem W (G n))) (hw : W ⊆ Ω)
    (h₂ : ∀ n, InteriorC2 (ds n)) (h₀ : ∀ n z, datumDiv (datum (G n)) z = 0)
    (live : ∀ x ∈ d.dom, ∀ᶠ n in atTop, x ∈ (ds n).dom)
    (limit : ∀ x ∈ d.dom, Tendsto (fun n => fderivWithin ℝ (ds n).sol (world 2) x)
      atTop (𝓝 (fderivWithin ℝ d.sol (world 2) x))) :
    ∀ x ∈ d.dom, physicalDiv d x = 0 := by
  intro x hx
  have h : Tendsto (fun n => physicalDiv (ds n) x) atTop (𝓝 (physicalDiv d x)) :=
    (magneticTrace.continuous.tendsto _).comp (limit x hx)
  refine tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds ?_
  filter_upwards [live x hx] with n hn
  exact constraint (ds n) hw (h₂ n) (h₀ n) x hn

end
end MHDFourCusp.MHD.MaterialPath

