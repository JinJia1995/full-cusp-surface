import MHDFourCusp.TiltedLowerCorePlan

/-!
# The endpoint source on the central interval

In the nonlinear part of an endpoint, three fifths of a power of the
minimum spacing are available. Passing from the weak norm to the input
of the normal matrix costs one half. Only one such passage is needed,
since the other factor is measured by the normal square.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

theorem endpoint_tenth {m J b B : ℝ} {w : State}
    (hm : 0 < m) (hj : m ≤ J)
    (hw : m^(b-3/5) * (Real.sqrt J * ‖w‖) ≤ B) :
    m^b * ‖w‖ ≤ m^(1/10 : ℝ) * B := by
  have h : m^(1/10 : ℝ) * m^(b-3/5) * Real.sqrt m = m^b := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm, ← Real.rpow_add hm]
    congr 1
    ring
  calc
    _ = m^(1/10 : ℝ) * (m^(b-3/5) * (Real.sqrt m * ‖w‖)) := by
      rw [← h, mul_assoc, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hj) (norm_nonneg w))
      (Real.rpow_nonneg hm.le _)).trans hw) (Real.rpow_nonneg hm.le _)

/-- The two inputs may have different signs. No inverse of M is used. -/
theorem endpoint_input_sq {m J b g C D T S : ℝ} {v w : State}
    (hm : 0 < m) (hj : m ≤ J) (hJ : J ≤ 1)
    (hg : 0 ≤ g) (_hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hv : m^b * ‖v‖ ≤ g*C*(m^b*Real.sqrt T + S))
    (hw : m^(b-3/5) * (Real.sqrt J * ‖w‖) ≤ g*D*S) :
    (m^b * ‖v+w‖)^2 ≤ g^2 * (2*(C+D)^2) * ((m^b*Real.sqrt T)^2 + S^2) := by
  have hu := Real.rpow_nonneg hm.le b
  have h₁ := (endpoint_tenth hm hj hw).trans
    (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hm.le
      (hj.trans hJ) (by norm_num)))
  let z := m^b*Real.sqrt T
  have hz : 0 ≤ z := mul_nonneg hu (Real.sqrt_nonneg _)
  have h₂ : m^b * ‖v+w‖ ≤ g*(C+D)*(z+S) := by
    apply ((mul_le_mul_of_nonneg_left (norm_add_le v w) hu).trans_eq
      (mul_add (m^b) ‖v‖ ‖w‖)).trans
    apply (add_le_add hv h₁).trans
    change g*C*(z+S) + g*D*S ≤ _
    linarith only [mul_nonneg (mul_nonneg hg hD) hz]
  calc
    _ ≤ (g*(C+D)*(z+S))^2 := pow_le_pow_left₀ (mul_nonneg hu (norm_nonneg _)) h₂ 2
    _ = (g*(C+D))^2 * (z+S)^2 := mul_pow _ _ _
    _ ≤ (g*(C+D))^2 * (2*(z^2 + S^2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (z-S)]) (sq_nonneg _)
    _ = _ := by unfold z; ring

variable {ι : Type} (I : Finset ι) (b T : ι → ℝ)

def endpointCost (C D : ℝ) : ℝ := 2*(C+D)^2 * (1 + I.card)

/-- Count the shared size S once for each occurrence in this sum. -/
theorem endpoint_input_sum (v w : ι → State)
    {m J g C D H S : ℝ}
    (hm : 0 < m) (hj : m ≤ J) (hJ : J ≤ 1)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hH : (∑ i ∈ I, (m^(b i)*Real.sqrt (T i))^2) ≤ H)
    (hv : ∀ i ∈ I, m^(b i) * ‖v i‖ ≤ g*C*(m^(b i)*Real.sqrt (T i) + S))
    (hw : ∀ i ∈ I, m^(b i-3/5) * (Real.sqrt J * ‖w i‖) ≤ g*D*S) :
    (∑ i ∈ I, (m^(b i) * ‖v i + w i‖)^2) ≤
      g^2 * endpointCost I C D * (H + S^2) := by
  have h₀ : 0 ≤ H := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hH
  apply (Finset.sum_le_sum fun i hi =>
    endpoint_input_sq hm hj hJ hg hC hD hS (hv i hi) (hw i hi)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      endpointCost, ← mul_assoc (g^2) (2*(C+D)^2) (1 + (I.card : ℝ)),
      mul_assoc (g^2 * (2*(C+D)^2)) (1 + (I.card : ℝ)) (H + S^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add hH (le_refl ((I.card : ℝ) * S^2))).trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) h₀, sq_nonneg S]

end MHDFourCusp.MHD.PressureEnergy.Fields
