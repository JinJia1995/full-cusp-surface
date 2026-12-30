import MHDFourCusp.TiltedRowTopCost
import MHDFourCusp.TiltedRowFixed
import MHDFourCusp.EntranceEndpointJoint

/-!
# Choosing the critical endpoint constant before the order

Only the first variation in the state columns is compared with
the density without J. Its coefficient is uniform in the word.
Higher variations, the geometric first variation and all clock
derivatives are charged to the integrable term.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

def endpointState (α : Word) :=
  let ξ := gradient (state d.q) d.p
  let w := jet α d.z d.x
  d.g d.x • frozenFineTest (c d.q d.p)
    (leading d.q.e (d.z d.x) ξ (Frame.H (Fin 2) State w))

def endpointHigher (α : Word) :=
  let ξ := gradient (state d.q) d.p
  let D := fun y => forcing d.q.e y - operator d.q.e y ξ
  d.g d.x • (frozenFineTest (c d.q d.p) (jet α (D ∘ d.z) d.x) -
    frozenFineTest (c d.q d.p)
      (leading d.q.e (d.z d.x) ξ (Frame.H (Fin 2) State (jet α d.z d.x))))

def endpointClock (α : Word) :=
  let O := operator d.q.e ∘ d.z
  let b := fun y => physicalTiltedArrayCLM (d.g y) (lowerClockSlope d.t d.g y) (gradient d.z d.x)
  d.g d.x • frozenFineTest (c d.q d.p) (interior 0 α O b d.x)

theorem endpoint_split (h : d.Regular) (α : Word) :
    d.topEndpoint α = d.endpointState α + d.endpointHigher α - d.endpointClock α := by
  obtain ⟨_,h₀,h₁,hn⟩ := h.clock.self_of_nhds
  have he := entrance_endpoint_native d.q d.t d.d₀ d.g d.x α h.time h.normal h.side
    h.clock_smooth h₀ h₁ hn h.smooth h.state_smooth h.slope_smooth
  let ξ := gradient (state d.q) d.p
  let D := fun y => forcing d.q.e y - operator d.q.e y ξ
  let b := fun y => physicalTiltedArrayCLM (d.g y) (lowerClockSlope d.t d.g y) (gradient d.z d.x)
  let O := operator d.q.e ∘ d.z
  change jet α (forcing d.q.e ∘ d.z) d.x - jet α d.topOperator d.x (gradient d.z d.x) =
    jet α (D ∘ d.z) d.x - interior 0 α O b d.x at he
  unfold topEndpoint
  rw [he,map_sub,smul_sub]
  simp only [endpointState,endpointHigher,endpointClock,topMap,fineTestMap_apply,smul_sub]
  dsimp only [D,ξ,O,b]
  abel

def TopBasis.critical (b : TopBasis) (C : ℝ) :=
  let CE := (2*b.M+1) * ((2*b.M+1)*b.M*(2*b.M+1))
  3*b.A * (b.G*nativeEndpointTestCost b.M*C) * ((1+CE)*b.L)

theorem endpoint_critical (b : TopBasis) {D : ℝ} {W : Set Q}
    (reg : NormalRows.Region (symbols b.e) b.K W) (hD : 1 ≤ D) :
    ∃ κ, 0 ≤ κ ∧ ∀ (v : NativeData) (T : ℝ), v.basis = b → v.TopRegular D T →
      ∀ α, v.topAbs α (v.endpointState α) ≤ κ*v.ε*(v.topWeight α*v.topState α) := by
  have hp := physical_region reg
  obtain ⟨C,_,h⟩ := entrance_endpoint_native_state_paid b.e D hp.compact hD
    (fun y hy => hp.smooth _ (hp.inside hy))
  refine ⟨|b.critical C|,abs_nonneg _,?_⟩
  intro v T hb hv α
  subst b
  have r := hv.regular
  have hz := physical_range_mem r.amp r.amp_le
    (z := state v.q v.p) (K := v.K) r.center
  have H := h v.q v.t v.d₀ v.g v.x α v.ε v.G₀ v.A₀ v.M v.L
    r.spacing r.amp r.amp_le r.units hz hv.fixed_low r.test r.center
    r.time r.valid r.inverse r.state_smooth r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
  let CE := (2*v.M+1)*((2*v.M+1)*v.M*(2*v.M+1))
  change |v.topPair α (v.endpointState α)| ≤
    (3*v.A₀*(v.G₀*v.ε*nativeEndpointTestCost v.M*C)*((1+CE)*v.L))*v.topState α at H
  calc
    _ ≤ v.topWeight α*((3*v.A₀*(v.G₀*v.ε*nativeEndpointTestCost v.M*C)*
        ((1+CE)*v.L))*v.topState α) := mul_le_mul_of_nonneg_left H (v.topWeight_nonneg r α)
    _ = v.basis.critical C * v.ε * (v.topWeight α * v.topState α) := by
      dsimp only [TopBasis.critical,basis,CE]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) r.amp.le)
      (mul_nonneg (v.topWeight_nonneg r α) (v.topState_nonneg r α))

theorem higher_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) (hD : 1 ≤ D) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C endpointHigher := by
  obtain ⟨Cg,Cn,hg,hn',h⟩ := entrance_endpoint_native_remainder_paid b.e n.N n.U D hc hu hD hr
  refine ⟨|b.common*Cg+b.common*Cn|,abs_nonneg _,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  obtain ⟨hp,hw⟩ := v.central_weight hn ha
  have H := h v.q v.t v.d₀ v.g v.x α v.m v.ε v.M v.L v.G₀ v.A₀
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center hp ha hw r.time
    r.valid r.inverse r.state_smooth r.normalized r.low_jets hv.fixed_low r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
  change v.topAbs α (v.endpointHigher α) ≤
    6*v.A₀*(v.testSize*v.S*(v.G₀*v.ε*‖fineTestMap v.normalizedCoeff‖*v.S)) *
      (v.m ^ (-(1/2:ℝ))*Cg + v.m ^ (-(2/5:ℝ))*Cn) at H
  have h₀ := v.charge r (s := -(1/2:ℝ)) (by norm_num) (v.fine_factor r)
    (mul_nonneg r.amp.le hg) (mul_le_of_le_one_left hg r.amp_le)
  have h₁ := v.charge r (s := -(2/5:ℝ)) (by norm_num) (v.fine_factor r)
    (mul_nonneg r.amp.le hn') (mul_le_of_le_one_left hn' r.amp_le)
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  rw [← fee_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₀ h₁)
  unfold fineFactor
  ring

theorem clock_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C endpointClock := by
  obtain ⟨C,hC,h⟩ := entrance_endpoint_clock_paid b.e n.N n.U hc hu hr
  refine ⟨|b.common*(T*C)|,abs_nonneg _,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  obtain ⟨hp,hw⟩ := v.central_weight hn ha
  have H := h v.q v.t v.d₀ v.g v.x α v.m v.ε v.M v.L v.G₀ v.A₀ T
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center hp ha hw r.time
    r.valid r.inverse r.state_smooth r.clock_smooth r.slope_smooth
    r.normalized r.low_jets hv.positive hv.branches r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
  change v.topAbs α (v.endpointClock α) ≤
    v.m ^ (-(2/5:ℝ)) * (6*v.A₀ * (v.testSize*v.S*
      (v.G₀*‖fineTestMap v.normalizedCoeff‖*T*C*v.S))) at H
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  refine le_trans (le_of_eq ?_) (v.charge r (s := -(2/5:ℝ)) (by norm_num)
    (v.fine_factor r) (mul_nonneg hv.positive hC) le_rfl)
  unfold fineFactor
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.endpoint_split
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.endpoint_critical
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.higher_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.clock_uniform
