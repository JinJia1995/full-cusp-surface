import MHDFourCusp.TiltedRowData

/-!
# Work of the time inputs of spatial singletons

The replaced word costs 3/10 of a power. The test column costs
another 1/2. Both factors are charged to the same scaled density.
No normal damping or compression is spent in this estimate.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis)
open Recovery.Product
open scoped ContDiff

theorem time_sum_bound (A : Point → Grad Q →L[ℝ] Rows)
    (z : Point → Q) (x : Point) (b : TimeCoeff) (α : Word) (N : ℕ)
    (g G u P C S : ℝ)
    (hN : α.length ≤ N) (hG : |g| ≤ G) (hu : 0 ≤ u)
    (hP : ‖b.M‖ ≤ P) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hslot : ∀ i ∈ α, i ≠ none →
      u * ‖lowerSpatialPre b (step i A x (timeMask (jet (α.erase i) (gradient z) x)))‖ ≤ C*S) :
    u * ‖g • b.M (lowerSpatialPre b (remainingTime α A z x))‖ ≤
      (G*P*(N*C))*S := by
  let I := Finset.univ.erase (none : Index)
  let Y := fun i : Index => step i A x (timeMask (jet (α.erase i) (gradient z) x))
  let V := lowerSpatialPre b
  have hsum : u * ‖V (remainingTime α A z x)‖ ≤ (N*C)*S := by
    change u * ‖V (∑ i ∈ I, α.count i • Y i)‖ ≤ _
    rw [map_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hu).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ I, (α.count i : ℝ)*(C*S) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hm : i ∈ α
        · rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hslot i hm (Finset.mem_erase.mp hi).1)
            (Nat.cast_nonneg _)
        · simp [List.count_eq_zero_of_not_mem hm]
      _ ≤ ∑ i, (α.count i : ℝ)*(C*S) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (α.length : ℝ)*(C*S) := by rw [← Finset.sum_mul,Recovery.count_sum]
      _ ≤ (N:ℝ)*(C*S) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (mul_nonneg hC hS)
      _ = _ := by ring
  let q := V (remainingTime α A z x)
  have hn := (b.M.le_opNorm q).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have hG₀ := (abs_nonneg g).trans hG
  have hP₀ := (norm_nonneg b.M).trans hP
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hG hn (norm_nonneg _) hG₀) hu).trans ?_
  calc
    _ = G*P*(u*‖q‖) := by ring
    _ ≤ G*P*((N*C)*S) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hG₀ hP₀)
    _ = _ := by ring

theorem time_pair_bound {m J r X Y S C D : ℝ}
    (hm : 0 < m) (hmin : m ≤ J)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hx : m ^ r * (Real.sqrt J * X) ≤ C*S)
    (hy : m ^ (r + 3/10) * Y ≤ D*S) :
    (m ^ r)^2 * (X*Y) ≤ m ^ (-(4/5:ℝ)) * (C*D) * S^2 := by
  have h₁ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) hX)
    (Real.rpow_nonneg hm.le r)).trans hx
  have h₂ := mul_le_mul h₁ hy (mul_nonneg (Real.rpow_nonneg hm.le _) hY) (mul_nonneg hC hS)
  have hw : m ^ (-(4/5:ℝ)) * m ^ r * Real.sqrt m * m ^ (r + 3/10) = (m ^ r)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm,← Real.rpow_add hm,← Real.rpow_add hm,
      sq,← Real.rpow_add hm]
    congr 1
    ring
  calc
    _ = m ^ (-(4/5:ℝ)) * ((m ^ r * (Real.sqrt m * X)) * (m ^ (r + 3/10) * Y)) := by
      rw [← hw]
      ring
    _ ≤ m ^ (-(4/5:ℝ)) * ((C*S)*(D*S)) := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hm.le _)
    _ = _ := by ring

namespace NativeData
variable (d : NativeData)

theorem spacing_word_bound (h : d.Regular) (α : Word) (hα : α ∈ d.I) :
    (d.u α)^2 * |d.spacing α| ≤ d.m ^ (-(4/5:ℝ)) * d.spacingCost * d.S^2 := by
  obtain ⟨hα₀,_,hN⟩ := d.orders hα
  let b := c d.q d.p
  let A := entrancePressureOperator d.q d.t d.d₀ d.g
  let E := d.g d.x • b.M (lowerSpatialPre b (remainingTime α A d.z d.x))
  let u := d.m ^ (power α + 3/10)
  have hu : 0 ≤ u := Real.rpow_nonneg h.lower.le _
  have hY : u * ‖E‖ ≤ (d.G₀*d.P*(d.N*d.slotCost))*d.S := by
    apply time_sum_bound A d.z d.x b α d.N (d.g d.x) d.G₀ u d.P d.slotCost d.S hN
      h.lapse_le hu h.physical.M (d.slot_nonneg h) d.S_nonneg
    intro i hi hin
    exact physical_time_slot d.q d.e d.t d.d₀ d.g d.x α i d.N d.m d.ε
      d.P d.K₂ d.K₀ d.K₁ d.B d.H₁ hi hin hN h.lower h.min h.spacing h.amp h.amp_le
      h.units h.smooth h.state_smooth h.clock_smooth h.lapse.ne' h.slope_smooth h.normalized
      (zero_le_one.trans h.physical.one) h.spacing_nonneg h.physical.C
      h.op_deriv h.unit_value h.unit_deriv (h.parameter_deriv i)
      (fun j _ hj => h.spacing_deriv j hj)
  have hX : d.m ^ power α * (Real.sqrt d.J * ‖d.Z α‖) ≤ curlColumnCost d.P * d.S :=
    entrance_curl_test d.q d.t d.d₀ d.g d.x α d.N d.m d.ε d.P h.lower h.amp.le h.amp_le
      h.time h.inverse h.min h.spacing hα₀ hN h.physical d.cut d.ν
  have hP := zero_le_one.trans h.physical.one
  have hC : 0 ≤ curlColumnCost d.P := by unfold curlColumnCost; positivity
  have hA := (norm_nonneg (d.f.A d.p)).trans h.metric
  have hw : |d.spacing α| ≤ 8*d.A₀*‖d.Z α‖*‖E‖ := by
    have hw₀ := lowerWork_norm d.G (d.W α) d.p d.a E (d.ambient h) h.speed h.tilt h.multiplier
    exact hw₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.metric (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
  have hxy := time_pair_bound h.lower h.min (norm_nonneg _) (norm_nonneg _) hC d.S_nonneg hX hY
  calc
    _ ≤ (d.u α)^2 * (8*d.A₀*‖d.Z α‖*‖E‖) :=
      mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    _ = 8*d.A₀ * ((d.m ^ power α)^2 * (‖d.Z α‖*‖E‖)) := by unfold NativeData.u; ring
    _ ≤ 8*d.A₀ * (d.m ^ (-(4/5:ℝ)) * (curlColumnCost d.P *
          (d.G₀*d.P*(d.N*d.slotCost))) * d.S^2) := mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = _ := by unfold spacingCost; ring

theorem spacing_sum_bound (h : d.Regular) :
    (∑ α ∈ d.I, (d.u α)^2 * |d.spacing α|) ≤ d.m ^ (-(4/5:ℝ)) * d.errorCost * d.S^2 := by
  refine (Finset.sum_le_sum (d.spacing_word_bound h)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,errorCost]
  ring

end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.spacing_sum_bound
