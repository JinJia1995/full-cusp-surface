import FullCuspData
import TerminalAtlas

/-!
# Removing the passive variables from a terminal cusp atlas

A smooth passive component cannot contribute to the cubic coefficient.
On writing the physical displacement as t³, the passive part of the
trace is differentiable with zero derivative at t = 0. The expansion
of the full trace determines the same derivative independently.
The singular set is preserved because the discarded derivatives are
bounded locally all the way to the terminal slice.
-/

namespace Cusp.FullShear.Aug
open Set Filter Asymptotics Cartesian Chain TerminalUpgrade
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E W : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section Trace

theorem cube_signed (x : ℝ) : signedCbrt (x^3) = x := by
  apply (show Odd (3 : ℕ) by decide).pow_injective
  exact signedCbrt_cube _

omit [InnerProductSpace ℝ E] in
/-- The coefficient in a cusp expansion is the ordinary derivative
of the trace composed with the cubic map, with either sign allowed. -/
theorem cubic_derivative [NormedSpace ℝ E] {u : ℝ → E} {q v : E}
    (h : (fun h => u h - q - signedCbrt h • v) =O[𝓝 0]
      (fun h => |h| ^ (2/3 : ℝ))) :
    HasDerivAt (fun t : ℝ => u (t^3)) v 0 := by
  have lim : Tendsto (fun t : ℝ => t^3) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.pow 3).tendsto (0 : ℝ)
  have rem : (fun t : ℝ => u (t^3) - q - t • v) =O[𝓝 0] (fun t => t^2) := by
    refine (h.comp_tendsto lim).congr ?_ ?_
    · intro t
      simp only [Function.comp_apply,cube_signed]
    · intro t
      simp only [Function.comp_apply,← abs_signedCbrt_sq,cube_signed,sq_abs]
  obtain ⟨c,hc⟩ := rem.bound
  have eq : u 0 = q := by
    have hz := hc.self_of_nhds
    simpa [sub_eq_zero] using hz
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add,zero_pow (by decide : 3 ≠ 0),eq] using
    rem.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

/-- The derivative of the passive trace in the cubic parameter vanishes
when the passive trace is differentiable in the physical displacement. -/
theorem passive_coefficient {u : ℝ → State E W} {q v : State E W}
    (h : (fun h => u h - q - signedCbrt h • v) =O[𝓝 0]
      (fun h => |h| ^ (2/3 : ℝ)))
    (reg : DifferentiableAt ℝ (passive ∘ u) 0) : passive v = 0 := by
  have h₁ := (passive (E := E) (W := W)).hasFDerivAt.comp_hasDerivAt 0 (cubic_derivative h)
  have hp : HasDerivAt (fun t : ℝ => t^3) 0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).pow 3
  have reg' : DifferentiableAt ℝ (passive ∘ u) ((0 : ℝ)^3) := by simpa using reg
  have h₂ := reg'.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t^3) 0 hp
  rw [map_zero] at h₂
  exact h₁.unique h₂

end Trace

section Clock

/-- The passive extension is defined on all of spacetime. Each coordinate
is the initial datum at the foot of its own constant-speed line. -/
def passiveFlow (b : ℝ) (Z₀ : Space 2 → FullClock.W) (x : Space 2) : FullClock.W :=
  FullClock.vec fun j => Z₀ (FullClock.foot x (FullClock.speed b j)) j

theorem passiveFlow_smooth {Z₀ : Space 2 → FullClock.W} (b : ℝ)
    (h : ContDiff ℝ ∞ Z₀) : ContDiff ℝ ∞ (passiveFlow b Z₀) := by
  apply FullClock.vec.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  have hfoot : ContDiff ℝ ∞ (fun x => FullClock.foot x (FullClock.speed b j)) :=
    contDiff_id.sub ((time 2).contDiff.smul contDiff_const)
  exact (FullClock.coord j).contDiff.comp (h.comp hfoot)

theorem passiveFlow_eq {Z₀ Z : Space 2 → FullClock.W} {b T : ℝ}
    (hZ : ContinuousOn Z {x | time 2 x ∈ Ico 0 T})
    (ht : ∀ x, time 2 x ∈ Ioo 0 T →
      DifferentiableAt ℝ Z x ∧ transport (FullClock.P b) Z x)
    (h₀ : ∀ x, time 2 x = 0 → Z x = Z₀ x)
    {x : Space 2} (hx : time 2 x ∈ Ico 0 T) :
    Z x = passiveFlow b Z₀ x := by
  apply PiLp.ext
  intro j
  rw [FullClock.solution hZ ht hx j, h₀ _ (FullClock.foot_time _ _)]
  rfl

end Clock

section Gradients

variable {F : Space n → State E W} {Z : Space n → W} {x : Space n} {T : ℝ}

theorem physical_norm (p : State E W) : ‖physical p‖ ≤ ‖p‖ :=
  WithLp.norm_fst_le E p

theorem state_norm (p : State E W) : ‖p‖ ≤ ‖physical p‖ + ‖passive p‖ := by
  have eq : p = lift (physical p) + extra (passive p) := pair_add _ _
  calc
    ‖p‖ = ‖lift (physical p) + extra (passive p)‖ := congrArg norm eq
    _ ≤ ‖lift (W := W) (physical p)‖ + ‖extra (E := E) (passive p)‖ := norm_add_le _ _
    _ = _ := congrArg₂ (· + ·) (WithLp.norm_equiv_symm_fst 2 E W _)
      (WithLp.norm_equiv_symm_snd 2 E W _)

theorem gradient_bounds (hd : DifferentiableAt ℝ F x) (he : (passive ∘ F) =ᶠ[𝓝 x] Z) :
    spatialGradSize (physical ∘ F) x ≤ spatialGradSize F x ∧
    spatialGradSize F x ≤ spatialGradSize (physical ∘ F) x + spatialGradSize Z x := by
  have hu := ((physical (E := E) (W := W)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hz := ((passive (E := E) (W := W)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp only [spatialGradSize, directional, hu, ← he.fderiv_eq (𝕜 := ℝ), hz,
    ContinuousLinearMap.comp_apply, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun _ _ => physical_norm _), Finset.sum_le_sum (fun _ _ =>
    state_norm _)⟩

omit [InnerProductSpace ℝ W] in
theorem grad_continuous [NormedSpace ℝ W] (hZ : ContDiff ℝ 1 Z) :
    Continuous (spatialGradSize Z) := by
  exact continuous_finset_sum _ fun _ _ =>
    ((hZ.continuous_fderiv le_rfl).clm_apply continuous_const).norm

/-- One may discard the passive component when testing singularity
in every backward spacetime neighborhood, including translated cells. -/
theorem singular_iff (ht : 0 < T)
    (hF : ∀ z, time n z ∈ Ioo 0 T → DifferentiableAt ℝ F z)
    (hZ : ContDiff ℝ 1 Z) (agree : ∀ z, time n z ∈ Ioo 0 T → passive (F z) = Z z)
    (p : Space n) :
    PhysicalGradientSingular (time n) (spatialGradSize (physical ∘ F)) T p ↔
      PhysicalGradientSingular (time n) (spatialGradSize F) T p := by
  have hg (z) (hz : time n z ∈ Ioo 0 T) :=
    gradient_bounds (hF _ hz) (Z := Z)
      (by
        filter_upwards [((time n).continuous.tendsto z).eventually (Ioo_mem_nhds hz.1 hz.2)]
          with u hu
        exact agree _ hu)
  have shrink {δ a : ℝ} (ha : a ∈ Ioo (T-min δ T) T) :
      a ∈ Ioo 0 T ∧ a ∈ Ioo (T-δ) T :=
    ⟨⟨lt_of_le_of_lt (sub_nonneg.mpr (min_le_right _ _)) ha.1,ha.2⟩,
      ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) ha.1,ha.2⟩⟩
  constructor
  · intro h r hr δ hδ b
    obtain ⟨z,hz,hzt,high⟩ := h r hr (min δ T) (lt_min hδ ht) b
    exact ⟨z,hz,(shrink hzt).2,high.trans_le (hg z (shrink hzt).1).1⟩
  · intro h r hr δ hδ b
    have ev := (grad_continuous hZ).continuousAt.eventually_lt continuousAt_const
      (lt_add_one (spatialGradSize Z p))
    obtain ⟨ρ,hρ,safe⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨z,hz,hzt,high⟩ := h (min r ρ) (lt_min hr hρ) (min δ T) (lt_min hδ ht)
      (b + (spatialGradSize Z p + 1))
    obtain ⟨near,inner⟩ := lt_min_iff.mp hz
    refine ⟨z,near,(shrink hzt).2,?_⟩
    have small := safe inner
    linarith only [high,(hg z (shrink hzt).1).2,small]

end Gradients

section Atlas

variable {R T : ℝ} {hr : 0 < R} {period : Fin n → ℝ} {hp : ∀ i, 0 < period i}
    {F : Space n → State E W} {Z : Space n → W}

/-- Identify the passive part of the fixed-position trace by uniqueness
of the time limit. At the top the passive extension can be differentiated
in the physical position independently of the amplitude coordinates. -/
theorem passive_trace (ht : 0 < T)
    (hZ : ContDiff ℝ 1 Z) (agree : ∀ x, time n x ∈ Ioo 0 T → passive (F x) = Z x)
    {z : Icc (lower R) (upper R period)} {p : ℝ} {u : ℝ → State E W}
    (lim : ∀ᶠ h in 𝓝 (0 : ℝ),
      Tendsto (fun t => F ((axes hr period hp).labelLine t z (p+h))) (𝓝[<] T) (𝓝 (u h))) :
    DifferentiableAt ℝ (passive ∘ u) 0 := by
  let ax := axes hr period hp
  let path := fun t h : ℝ => ax.labelLine t z (p+h)
  have smooth : DifferentiableAt ℝ (path T) 0 :=
    ((ax.labelLine_deriv T z _).differentiableAt.comp 0
      (differentiableAt_const _ |>.add differentiableAt_id))
  have hd : DifferentiableAt ℝ (Z ∘ path T) 0 :=
    (hZ.differentiable le_rfl _).comp 0 smooth
  apply hd.congr_of_eventuallyEq
  filter_upwards [lim] with h hh
  have pos : Continuous (fun t => ax.point t z) :=
    continuous_iff_continuousAt.mpr fun t => (ax.velocity z t).continuousAt
  have cont : Continuous (fun t => path t h) :=
    pos.add ((continuous_const.sub ((Cartesian.longitudinal n).continuous.comp pos)).smul
      continuous_const)
  have hz : Tendsto (fun t => Z (path t h)) (𝓝[<] T) (𝓝 (Z (path T h))) :=
    ((hZ.continuous.comp cont).tendsto T).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (((passive (E := E) (W := W)).continuous.tendsto _).comp hh) hz ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t htime
  exact agree (path t h) (by rwa [(ax.labelLine_coord _ _ _).1])

/-- The spacing and its first two label derivatives are unchanged.
The vector coefficient is projected onto the physical state. -/
theorem project_atlas (ht : 0 < T)
    (hF : ∀ x, time n x ∈ Ioo 0 T → DifferentiableAt ℝ F x)
    (hZ : ContDiff ℝ 1 Z) (agree : ∀ x, time n x ∈ Ioo 0 T → passive (F x) = Z x)
    (atlas : TerminalCuspAtlas hr period hp F T) :
    TerminalCuspAtlas hr period hp (physical ∘ F) T := by
  obtain ⟨P,J,J₁,J₂,q,r,hP,hJ,nonneg,zero,sing,contact⟩ := atlas
  refine ⟨P,J,J₁,J₂,physical ∘ q,physical ∘ r,hP,hJ,nonneg,zero,?_,?_⟩
  · intro x
    exact (singular_iff ht hF hZ agree x).trans (sing x)
  intro z hz
  obtain ⟨inside,dq,derivatives,pos,nonzero,u,lim,rem⟩ := contact z hz
  have hlim := lim 0
  simp only [latticeShift, Pi.zero_apply, zero_zsmul, Finset.sum_const_zero, add_zero] at hlim
  have diff := passive_trace ht hZ agree hlim
  have hv := passive_coefficient rem diff
  have hc : signedCbrt (6 / J₂ z) ≠ 0 := by
    intro h
    have eq := signedCbrt_cube (6 / J₂ z)
    rw [h,zero_pow (by decide : 3 ≠ 0)] at eq
    exact (div_pos (by norm_num) pos).ne eq
  rw [map_smul] at hv
  have hrz := (smul_eq_zero.mp hv).resolve_left hc
  let L := physical (E := E) (W := W)
  refine ⟨inside, L.hasFDerivAt.comp_hasDerivAt _ dq, derivatives, pos, ?_,
    L ∘ u, ?_, ?_⟩
  · intro h
    exact nonzero ((state_zero_iff _).mpr ⟨h,hrz⟩)
  · intro m
    filter_upwards [lim m] with h hh
    exact (L.continuous.tendsto _).comp hh
  · refine ((L.isBigO_comp _ _).trans rem).congr_left fun h => ?_
    simp only [Function.comp_apply, map_smul, map_sub, L]

end Atlas

/-! ## From the actual augmented solution to its physical part -/

section Projection
open MeasureTheory FullCurrent

variable {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E}
  {F : Space 2 → State E FullClock.W} {T b : ℝ} {χ : ℝ → ℝ} {d : Plane → ℝ}
  {f : ℝ → E} {J : Jets 2 E}

/-- The passive equation follows directly from the block form. -/
theorem passive_transport {x : Space 2} (hF : DifferentiableAt ℝ F x)
    (eq : equation (longitudinal A D FullClock.dCoeff FullClock.kCoeff (FullClock.P b))
      (transverse D FullClock.dCoeff FullClock.kCoeff) F x) :
    transport (FullClock.P b) (passive ∘ F) x := by
  have h := congrArg (passive (E := E) (W := FullClock.W)) eq
  have hz := ((passive (E := E) (W := FullClock.W)).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  unfold transport
  rw [hz]
  simpa only [longitudinal,transverse,map_add,map_sum,map_zero,passive_block,
    ContinuousLinearMap.zero_apply,Finset.sum_const_zero,add_zero] using h

theorem passive_continuous
    (cont : ∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt F {y | 0 ≤ time 2 y} x) :
    ContinuousOn (passive ∘ F) {x | time 2 x ∈ Ico 0 T} :=
  (passive (E := E) (W := FullClock.W)).continuous.comp_continuousOn fun x hx =>
    (cont x hx).mono fun _ h => h.1

/-- The a.e. trace of the passive data fixes all values at time zero.
No choice of a continuous representative is needed for J. -/
theorem passive_initial (ht : 0 < T) (hc : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d)
    (trace : ∀ᵐ z ∂volume, F (spatial 2 z) =
      lift (f (z 0)) + pairJets J (FullClock.jets χ d) [] z)
    (cont : ∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt F {y | 0 ≤ time 2 y} x) :
    ∀ x, time 2 x = 0 → (passive ∘ F) x = FullClock.data χ d x := by
  have he : (passive ∘ F) ∘ spatial 2 =ᵐ[volume] FullClock.data χ d ∘ spatial 2 := by
    filter_upwards [trace] with z hz
    simp only [Function.comp_apply,hz,map_add,passive_lift,zero_add,pairJets,passive_pair]
    rfl
  have h₁ : Continuous ((passive ∘ F) ∘ spatial 2) :=
    (passive_continuous cont).comp_continuous (spatial 2).continuous fun z =>
      show time 2 (spatial 2 z) ∈ Ico (0:ℝ) T from ⟨le_rfl,ht⟩
  have h₂ := (FullClock.data_smooth hc hd).continuous.comp (spatial 2).continuous
  have same := (h₁.ae_eq_iff_eq volume h₂).mp he
  intro x hx
  let z : Strip.Point 2 := fun i => x (some i)
  have rep : spatial 2 z = x := by
    funext i
    cases i with
    | none => exact hx.symm
    | some j => rfl
  exact rep ▸ (show (passive ∘ F) (spatial 2 z) = FullClock.data χ d (spatial 2 z)
    from congrFun same z)

theorem clock_transport
    (eq : ∀ x, time 2 x ∈ Ioo 0 T →
      ContDiffAt ℝ 1 F x ∧
      equation (longitudinal A D FullClock.dCoeff FullClock.kCoeff (FullClock.P b))
        (transverse D FullClock.dCoeff FullClock.kCoeff) F x) :
    ∀ x, time 2 x ∈ Ioo 0 T →
      DifferentiableAt ℝ (passive ∘ F) x ∧ transport (FullClock.P b) (passive ∘ F) x := by
  intro x hx
  have df := (eq x hx).1.differentiableAt le_rfl
  exact ⟨(passive (E := E) (W := FullClock.W)).differentiableAt.comp x df,
    passive_transport df (eq x hx).2⟩

theorem clock_projection {R : ℝ} {hr : 0 < R} {period : Fin 2 → ℝ}
    {hp : ∀ i, 0 < period i} (ht : 0 < T)
    (hc : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d)
    (trace : ∀ᵐ z ∂volume, F (spatial 2 z) =
      lift (f (z 0)) + pairJets J (FullClock.jets χ d) [] z)
    (cont : ∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt F {y | 0 ≤ time 2 y} x)
    (eq : ∀ x, time 2 x ∈ Ioo 0 T →
      ContDiffAt ℝ 1 F x ∧
      equation (longitudinal A D FullClock.dCoeff FullClock.kCoeff (FullClock.P b))
        (transverse D FullClock.dCoeff FullClock.kCoeff) F x)
    (atlas : TerminalCuspAtlas hr period hp F T) :
    (∀ x, time 2 x ∈ Ico 0 T →
      passive (F x) = passiveFlow b (FullClock.data χ d) x) ∧
      TerminalCuspAtlas hr period hp (physical ∘ F) T := by
  have he (x) (hx : time 2 x ∈ Ico 0 T) :=
    passiveFlow_eq (passive_continuous cont) (clock_transport eq)
      (passive_initial ht hc hd trace cont) hx
  exact ⟨he, project_atlas ht (fun x hx => (eq x hx).1.differentiableAt le_rfl)
    ((passiveFlow_smooth b (FullClock.data_smooth hc hd)).of_le (by simp))
    (fun x hx => he x (Ioo_subset_Ico_self hx)) atlas⟩

/-- On the uncut part of each passive characteristic the projected
field satisfies the equation for the intended change of time. -/
theorem clock_equation [FiniteDimensional ℝ E] (ht : 0 < T)
    (hc : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d)
    (trace : ∀ᵐ z ∂volume, F (spatial 2 z) =
      lift (f (z 0)) + pairJets J (FullClock.jets χ d) [] z)
    (cont : ∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt F {y | 0 ≤ time 2 y} x)
    (eq : ∀ x, time 2 x ∈ Ioo 0 T →
      ContDiffAt ℝ 1 F x ∧
      equation (longitudinal A D FullClock.dCoeff FullClock.kCoeff (FullClock.P b))
        (transverse D FullClock.dCoeff FullClock.kCoeff) F x)
    {x : Space 2} (hx : time 2 x ∈ Ioo 0 T)
    (hp : F x ∈ domain D B Ω FullClock.dCoeff FullClock.kCoeff)
    (cut : ∀ j, χ (Cartesian.longitudinal 2 x - time 2 x * FullClock.speed b j) = 1) :
    tiltedEquation d A D (physical ∘ F) x := by
  obtain ⟨hc',hk'⟩ := FullClock.readout (passive_continuous cont) (clock_transport eq)
    (passive_initial ht hc hd trace cont) (Ioo_subset_Ico_self hx) cut
  have row := ((equation_iff ((eq x hx).1.differentiableAt le_rfl) hp).mp (eq x hx).2).1
  change scale FullClock.dCoeff (F x) = lapse d x at hc'
  change FullClock.kCoeff (passive (F x)) = slope d x at hk'
  rw [hc',hk'] at row
  exact row

end Projection

end
end Cusp.FullShear.Aug
#print axioms Cusp.FullShear.Aug.passive_coefficient
#print axioms Cusp.FullShear.Aug.passiveFlow_smooth
#print axioms Cusp.FullShear.Aug.singular_iff
#print axioms Cusp.FullShear.Aug.project_atlas
#print axioms Cusp.FullShear.Aug.clock_projection
#print axioms Cusp.FullShear.Aug.clock_equation
