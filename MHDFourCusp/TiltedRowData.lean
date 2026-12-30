import MHDFourCusp.TiltedRowIdentity
import MHDFourCusp.TiltedRowSlot
import MHDFourCusp.TiltedRowBudget
import MHDFourCusp.TiltedLowerWordRecovery
import MHDFourCusp.TiltedLowerMaterialBalance

/-!
# Common data for the native lower row

All lower words use the same physical chart and multiplier. The
constants refer to the normalized chart, to derivatives of the
prescribed clock, or to the original physical coefficient bounds.
The only bounds on jets of the state supplied here are low-order ones.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open PressureEnergy (Fields)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

structure NativeData where
  q : Chart
  e : Eigen
  t : Point →L[ℝ] ℝ
  d₀ : Point
  g : Point → ℝ
  cut : ℝ → ℝ
  ν : ℝ
  x : Point
  N : ℕ
  m : ℝ
  ε : ℝ
  K : Set Q
  M : ℝ
  L : ℝ
  P : ℝ
  U : ℝ
  CF : ℝ
  CO : ℝ
  G₀ : ℝ
  A₀ : ℝ
  P₀ : ℝ
  Γ : ℝ
  B : ℝ
  H₁ : ℝ
  K₀ : ℝ
  K₁ : ℝ
  K₂ : ℝ

namespace NativeData
variable (d : NativeData)

def F := affineClock d.t d.d₀ d.g
def p := d.F d.x
def J := d.q.J d.p
def z := state d.q ∘ d.F
def zN := LowerMatrix.normalized d.ε ∘ d.z
def a := lowerClockSlope d.t d.g d.x
def θ : Point → InterceptParam := fun y => (d.zN y,d.g y,lowerClockSlope d.t d.g y)
def G := PressureEnergy.Solution.graph d.q d.cut d.ν
def f := d.G.fields
def W := entranceWordColumn d.q d.t d.d₀ d.g
def Z := fun α => d.G.Z (d.W α) d.p
def I := Hierarchy.lower d.N
def u := fun α => d.m ^ power α
def H₀ := lowerWordMass d.q d.t d.d₀ d.g d.cut d.ν d.x d.N d.m
def V := ∑ α ∈ d.I, (d.u α)^2 * mass d.G (d.W α) d.t d.d₀ d.g d.x
def S := pulledScaledSize d.q d.F d.ε d.N d.m d.x
def R := 8 + 12*(d.L^2*d.M)
def Q₀ := d.f.lowerNormalSum d.p d.a d.I d.u d.Z
def r := - D dt (d.q.J ∘ d.F) d.x
def E := physicalInput d.q d.t d.d₀ d.g d.x
def spacing := nativeSpacingWork d.q d.t d.d₀ d.g d.cut d.ν d.x
def total := ∑ α ∈ d.I, (d.u α)^2 * |nativeRow d.G (d.W α) d.p d.a (d.g d.x)|

def mainCost := (1+2*d.P) * rowSourceCost (d.N-1) d.U d.CF d.CO d.P₀ d.Γ d.K₂ d.B *
  lowerWordCost d.M d.L
def squaredCost := Fields.nativeRowCost d.I d.mainCost
def slotCost := timeSlotCost d.P d.K₂ d.K₀ d.K₁ d.B d.H₁
def spacingCost := 8*d.A₀ * curlColumnCost d.P * (d.G₀*d.P*(d.N*d.slotCost))
def errorCost := (d.I.card : ℝ)*d.spacingCost

structure Regular : Prop where
  amp : 0 < d.ε
  amp_le : d.ε ≤ 1
  units : d.q.e = d.e.scaled d.ε
  lower : 0 < d.m
  min : d.m ≤ d.J
  spacing : d.J ≤ 1
  lapse : 0 < d.g d.x
  lapse_le : |d.g d.x| ≤ d.G₀
  time : d.t dt = 1
  normal : d.t db = 0
  side : ∀ i : Axis, d.t (dy i) = 0
  clock : ∀ᶠ y in 𝓝 d.x, DifferentiableAt ℝ d.g y ∧
    D dt d.g y = 0 ∧ D db d.g y = 0 ∧ d.g y ≠ 0
  valid : ∀ᶠ y in 𝓝 d.x, d.q.Valid (d.F y)
  inverse : ∀ᶠ y in 𝓝 d.x, d.g y ≠ 0 ∧ d.g (clockChange d.t dt d.g y) = d.g y
  smooth : PressureWord.Smooth d.q d.p
  state_smooth : ContDiffAt ℝ ∞ d.z d.x
  clock_smooth : ContDiffAt ℝ ∞ d.g d.x
  slope_smooth : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => d.t y * D (dy i) d.g y) d.x
  word_diff : ∀ α ∈ d.I, DifferentiableAt ℝ
    (nativeAffineWord d.t d.d₀ d.g α (state d.q)) d.p
  normalized : ∀ᶠ y in 𝓝 d.x, (symbols d.e).RegularAt (d.zN y)
  test : StripNorm.UniformTest (symbols d.e) Top.form d.K d.M d.L
  center : d.zN d.x ∈ d.K
  physical : SmallChange.Bounds d.q d.p d.ε d.P
  metric : ‖d.f.A d.p‖ ≤ d.A₀
  speed : ∀ i : Axis, PressureEnergy.axis (d.f.U d.p) i.succ ≤ 7/4
  tilt : ∑ i, |d.a i| ≤ 1/4
  drift : ∀ i : Axis, |d.G.d i d.p| ≤ 7/4
  multiplier : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2
  low_one : 1 ≤ d.U
  low_jets : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
    d.m ^ low β * ‖jet β d.zN d.x‖ ≤ d.U
  composition : RowComposition d.e (d.N-1) d.K d.U d.CF d.CO
  mask : ∀ ν, ‖clockMaskCLM ν‖ ≤ d.P₀
  branches : ∀ (ν : ClockBranch) (β : Word), β.length ≤ d.N-1 →
    ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) ν)) d.x‖ ≤ d.Γ
  spacing_nonneg : 0 ≤ d.H₁
  spacing_deriv : ∀ i : Index, i ≠ none →
    |step i (d.q.J ∘ d.F) d.x| ≤ d.H₁*Real.sqrt d.J
  parameter_deriv : ∀ i : Index, ‖step i d.θ d.x‖ ≤ d.B
  unit_value : ‖unitTilted d.e (d.θ d.x)‖ ≤ d.K₀
  unit_deriv : ‖fderiv ℝ (unitTilted d.e) (d.θ d.x)‖ ≤ d.K₁
  op_deriv : ‖fderiv ℝ (tiltedCoeff d.e) (d.θ d.x)‖ ≤ d.K₂

theorem orders {α : Word} (hα : α ∈ d.I) :
    0 < α.length ∧ α.length ≤ d.N-1 ∧ α.length ≤ d.N := by
  obtain ⟨h₀,h₁⟩ := Finset.mem_erase.mp hα
  have h := StripNorm.mem_lowWords.mp h₁
  exact ⟨List.length_pos_of_ne_nil h₀,by omega,by omega⟩

theorem u_pos (h : d.Regular) (α : Word) : 0 < d.u α := Real.rpow_pos_of_pos h.lower _

theorem H_nonneg : 0 ≤ d.H₀ := by
  unfold H₀ lowerWordMass
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem S_nonneg : 0 ≤ d.S := Real.sqrt_nonneg _

theorem R_one (h : d.Regular) : 1 ≤ d.R := by
  have hM := zero_le_one.trans h.test.major
  unfold R
  linarith only [mul_nonneg (sq_nonneg d.L) hM]

theorem ambient (h : d.Regular) : d.f.U d.p ∈ Ω := h.smooth.valid.ambient

theorem mass_bounds (h : d.Regular) : 0 ≤ d.V ∧ d.H₀ ≤ d.R*d.V := by
  have hV := entrance_mass_sum d.q d.t d.d₀ d.g d.cut d.ν d.x d.N d.m
    h.amp h.units h.test h.center (h.lower.le.trans h.min) h.spacing
    (d.ambient h) h.multiplier h.speed h.drift h.tilt
  exact ⟨hV.1,hV.2.1⟩

theorem slot_nonneg (h : d.Regular) : 0 ≤ d.slotCost :=
  time_slot_cost_nonneg (zero_le_one.trans h.physical.one)
    ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv) ((norm_nonneg (unitTilted d.e (d.θ d.x))).trans h.unit_value)
    ((norm_nonneg (fderiv ℝ (unitTilted d.e) (d.θ d.x))).trans h.unit_deriv) ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
    h.spacing_nonneg

theorem error_nonneg (h : d.Regular) : 0 ≤ d.errorCost := by
  have hP := zero_le_one.trans h.physical.one
  have hG := (abs_nonneg (d.g d.x)).trans h.lapse_le
  have hA := (norm_nonneg (d.f.A d.p)).trans h.metric
  have hs := d.slot_nonneg h
  unfold errorCost spacingCost curlColumnCost
  positivity

theorem squared_nonneg : 0 ≤ d.squaredCost := by
  unfold squaredCost Fields.nativeRowCost
  positivity

end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.mass_bounds
