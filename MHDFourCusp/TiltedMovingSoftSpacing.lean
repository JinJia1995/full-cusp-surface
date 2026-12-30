import MHDFourCusp.TiltedMovingSoftSlot

/-!
# Spacing error at the reduced weight

The half power is always recovered from the actual minimum. Only the
three-tenths shift is taken from the new derivative base.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis)
open Recovery.Product
open scoped ContDiff

theorem weighted_time_pair {m w J r X Y S C D : ℝ}
    (hm : 0 < m) (hmw : m ≤ w) (hmin : m ≤ J)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hx : w ^ r * (Real.sqrt J * X) ≤ C*S)
    (hy : w ^ (r + 3/10) * Y ≤ D*S) :
    (w ^ r)^2 * (X*Y) ≤ m ^ (-(4/5:ℝ)) * (C*D) * S^2 := by
  have hw := hm.trans_le hmw
  have u := Real.rpow_nonneg hw.le r
  have h₁ : m ^ (0:ℝ) * (Real.sqrt J * (w^r * X)) ≤ C*S := by
    rw [Real.rpow_zero,one_mul,mul_left_comm]
    exact hx
  have h₂ : m ^ ((0:ℝ) + 3/10) * (w^r * Y) ≤ D*S := by
    rw [zero_add]
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hmw (by norm_num : (0:ℝ) ≤ 3/10))
      (mul_nonneg u hY)).trans ?_
    rw [mul_left_comm,← mul_assoc,← Real.rpow_add hw]
    exact hy
  have h := time_pair_bound hm hmin (mul_nonneg u hX) (mul_nonneg u hY) hC hS h₁ h₂
  rw [Real.rpow_zero,one_pow,one_mul] at h
  exact (le_of_eq (by ring)).trans h

namespace NativeData
variable (d : NativeData) {w : ℝ}


theorem spacing_word_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1) (hmw : d.m ≤ w) (α : Word) (hα : α ∈ d.I) :
    ((d.weighted w).u α)^2 * |d.spacing α| ≤ d.m ^ (-(4/5:ℝ)) * d.spacingCost * (d.plain w)^2 := by
  obtain ⟨hα₀,_,hN⟩ := d.orders hα
  let b := c d.q d.p
  let A := entrancePressureOperator d.q d.t d.d₀ d.g
  let E := d.g d.x • b.M (lowerSpatialPre b (remainingTime α A d.z d.x))
  let u := w ^ (power α + 3/10)
  have hu : 0 ≤ u := Real.rpow_nonneg hw.1.le _
  have hS : 0 ≤ d.plain w := Real.sqrt_nonneg _
  have hY : u * ‖E‖ ≤ (d.G₀*d.P*(d.N*d.slotCost))*(d.plain w) := by
    apply time_sum_bound A d.z d.x b α d.N (d.g d.x) d.G₀ u d.P d.slotCost (d.plain w) hN
      h.lapse_le hu h.physical.M (d.slot_nonneg h) hS
    intro i hi hin
    exact physical_time_at d.q d.e d.t d.d₀ d.g d.x α i d.N w d.ε
      d.P d.K₂ d.K₀ d.K₁ d.B d.H₁ hi hin hN hw.1 hw.2 (h.lower.le.trans h.min) h.spacing h.amp h.amp_le
      h.units h.smooth h.state_smooth h.clock_smooth h.lapse.ne' h.slope_smooth h.normalized
      (zero_le_one.trans h.physical.one) h.spacing_nonneg h.physical.C
      h.op_deriv h.unit_value h.unit_deriv (h.parameter_deriv i)
      (fun j _ hj => h.spacing_deriv j hj)
  have hX : w ^ power α * (Real.sqrt d.J * ‖d.Z α‖) ≤ curlColumnCost d.P * (d.plain w) :=
    curl_test_at d.q d.t d.d₀ d.g d.x α d.N w d.ε d.P hw.1 h.amp.le h.amp_le
      h.time h.inverse (h.lower.le.trans h.min) h.spacing hα₀ hN h.physical d.cut d.ν
  have hP := zero_le_one.trans h.physical.one
  have hC : 0 ≤ curlColumnCost d.P := by unfold curlColumnCost; positivity
  have hA := (norm_nonneg (d.f.A d.p)).trans h.metric
  have hwork : |d.spacing α| ≤ 8*d.A₀*‖d.Z α‖*‖E‖ := by
    have hw₀ := lowerWork_norm d.G (d.W α) d.p d.a E (d.ambient h) h.speed h.tilt h.multiplier
    exact hw₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.metric (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
  have hxy := weighted_time_pair h.lower hmw h.min (norm_nonneg _) (norm_nonneg _) hC hS hX hY
  calc
    _ ≤ ((d.weighted w).u α)^2 * (8*d.A₀*‖d.Z α‖*‖E‖) :=
      mul_le_mul_of_nonneg_left hwork (sq_nonneg _)
    _ = 8*d.A₀ * ((w ^ power α)^2 * (‖d.Z α‖*‖E‖)) := by change (w ^ power α)^2 * _ = _; ring
    _ ≤ 8*d.A₀ * (d.m ^ (-(4/5:ℝ)) * (curlColumnCost d.P *
          (d.G₀*d.P*(d.N*d.slotCost))) * (d.plain w)^2) := mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = _ := by unfold spacingCost; ring

theorem spacing_sum_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1) (hmw : d.m ≤ w) :
    (∑ α ∈ d.I, ((d.weighted w).u α)^2 * |d.spacing α|) ≤ d.m ^ (-(4/5:ℝ)) * d.errorCost * (d.plain w)^2 := by
  refine (Finset.sum_le_sum (d.spacing_word_at h hw hmw)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,errorCost]
  ring


theorem native_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1) (hmw : d.m ≤ w)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U)
    {G L H c Λ B C ν₀ Δ : ℝ}
    (hr : c * d.g d.x * d.ε ≤ d.r)
    (hν : d.ν = ν₀ / d.ε) (hcut : LowerMatrix.Profile d.cut (Δ*d.ε^2))
    (hx : |d.p (some 0)| ≤ Δ*d.ε^2) (hC : d.squaredCost ≤ C)
    (hplan : LowerMatrix.Plan G L H c
      (LowerMatrix.jointThreshold Λ d.A₀ B C d.R) ν₀ Δ) :
    let e := d.weighted w
    e.total ≤ (1/8*d.g d.x*d.f.m' d.p)*e.Q₀ + (1/8*d.r)*e.V +
      (1/8*c*d.g d.x*d.ε)*(d.plain w)^2 +
        d.m ^ (-(4/5:ℝ)) * d.errorCost * (d.plain w)^2 := by
  exact (d.critical_eighth_at h hw hlow hr hν hcut hx hC hplan).trans
    (add_le_add le_rfl (d.spacing_sum_at h hw hmw))

#print axioms spacing_sum_at
#print axioms native_at
end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

