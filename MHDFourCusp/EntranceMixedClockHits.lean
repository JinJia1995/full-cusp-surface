import MHDFourCusp.EntranceMixedClockBudget
import MHDFourCusp.TiltedLowWordDrift
import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.RecoveryProductChain
import MHDFourCusp.TiltedMixedWeight
import MHDFourCusp.RecoveryProductShift
import MHDFourCusp.PressureCompositionHomogeneous
import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open Commutator (splits)
open PressureRows (Chart Axis D dy)
open scoped ContDiff

/-- Convert the physical packed weak jets from the amplitude-weighted
density with a single amplitude factor and no spacing loss. -/
theorem entrance_weak_pulled_state (q : Chart) (F : Point → Point) (x : Point)
    (N : ℕ) (m ε : ℝ)
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hJ : 0 ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (α : Word) (hα : 0 < α.length) (hN : α.length ≤ N) :
    m ^ Products.power α * Real.sqrt (q.J (F x)) * ‖jet α (state q ∘ F) x‖ ≤
      ε⁻¹ * pulledScaledSize q F ε N m x := by
  let S := pulledScaledSize q F ε N m x
  let J := q.J (F x)
  have hp (β : Word) : Products.power β = power β := by
    rw [Products.power, power, StripNorm.lowPower, Top.count_eq] <;> rfl
  have hn (w : Q) : ε * ‖w‖ ≤ ‖SmallDensity.scaled ε w‖ := by
    simpa only [Top.lowCutScale_apply] using Top.lowCutScale_norm_lower he he₁ w
  have hf (β : Word) (hb : 0 < β.length) (hβ : β.length ≤ N) :
      m ^ Products.power β * Real.sqrt J * ‖jet β (state q ∘ F) x‖ ≤ ε⁻¹*S := by
    rw [hp]
    let w := pulledStateJet q F β x
    have h0 := (pulled_scaled_geometry_and_state q F ε x hm hJ hJ₁ hb hβ).2
    have hew : ε * (m ^ power β * Real.sqrt J * ‖w‖) ≤ S := calc
      _ = (m ^ power β * Real.sqrt J) * (ε * ‖w‖) := by ring
      _ ≤ (m ^ power β * Real.sqrt J) * ‖SmallDensity.scaled ε w‖ :=
        mul_le_mul_of_nonneg_left (hn w) (mul_nonneg (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _))
      _ ≤ S := by simpa only [mul_assoc] using h0
    exact (le_inv_mul_iff₀ he).2 hew
  exact hf α hα hN

/-- A weakly measured native value source on the actual pulled chart.
The conversion from the amplitude-scaled packed density costs only an
amplitude constant; it costs no additional spacing power. -/
theorem entrance_weak_native_rhs (q : Chart) (F : Point → Point) (x : Point)
    (N : ℕ) (m ε B C : ℝ) (K : Set Q)
    (hm : 0 < m) (hm₁ : m ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hJ : 0 ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (hs : ContDiffAt ℝ ∞ (state q ∘ F) x) (hk : state q (F x) ∈ K)
    (hcost : Products.Derivatives K N C (ValueRate.rhs (symbols q.e)))
    (hlow : Products.Sup N m B (state q ∘ F) x)
    (α : Word) (hα : 0 < α.length) (hN : α.length ≤ N) :
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖jet α (nativeRhs q ∘ F) x‖) ≤
      Products.cost N C B * (ε⁻¹ * pulledScaledSize q F ε N m x) := by
  have hp (β : Word) : Products.power β = power β := by
    rw [Products.power, power, StripNorm.lowPower, Top.count_eq] <;> rfl
  let S := pulledScaledSize q F ε N m x
  let J := q.J (F x)
  have hf := entrance_weak_pulled_state q F x N m ε hm he he₁ hJ hJ₁
  have hh := Products.homogeneous_composition hlow hm hm₁ (Real.sqrt_nonneg J)
    (mul_nonneg (inv_nonneg.mpr he.le) (Real.sqrt_nonneg _)) hf hs hcost hk hα hN
  simpa only [hp, mul_assoc] using hh


/-- The nonlinear part of the actual fixed-projection value source in
formula (4), paired with a weak top test. No subtraction estimate is
used: all the terms have at least two positive derivative blocks. -/
theorem entrance_projected_nonlinear_pair
    (q : Chart) (F : Point → Point) (x : Point)
    (N : ℕ) (m ε B C Z U : ℝ) (K : Set Q)
    (hm : 0 < m) (hm₁ : m ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (hs : ContDiffAt ℝ ∞ (state q ∘ F) x) (hk : state q (F x) ∈ K)
    (hcost : Products.Derivatives K N C (fderiv ℝ (valueProjection q.e (q.V (F x)))))
    (hlow : Products.Sup N m B (state q ∘ F) x)
    (α : Word) (hp : 1 ≤ power α) (hN : α.length ≤ N) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hweight : m ^ power α * (Real.sqrt (q.J (F x)) * Z) ≤ U) :
    let R := nonlinear α (valueProjection q.e (q.V (F x))) (state q ∘ F) x
    m ^ (2*power α) * (Z * ‖R‖) ≤
      m ^ (-(1/10 : ℝ)) * (U * ((2:ℝ)^N *
        (Products.cost N C B * (ε⁻¹ * pulledScaledSize q F ε N m x)))) := by
  intro R
  have hJ : 0 ≤ q.J (F x) := hm.le.trans hmJ
  have heS : 0 ≤ ε⁻¹ * pulledScaledSize q F ε N m x :=
    mul_nonneg (inv_nonneg.mpr he.le) (Real.sqrt_nonneg _)
  have hP : Products.power α = power α := by
    rw [Products.power, power, StripNorm.lowPower, Top.count_eq] <;> rfl
  have hG : (9/10 : ℝ) ≤ Products.power α := by rw [hP]; linarith
  have h := Products.nonlinear_weak_gain hlow hm hm₁ (Real.sqrt_nonneg _) heS
    (entrance_weak_pulled_state q F x N m ε hm he he₁ hJ hJ₁)
    hs hcost hk hN hG
  rw [hP, mul_assoc] at h
  simpa only [show (9/10 : ℝ)-1 = -(1/10 : ℝ) by norm_num] using
    (weak_pair_shift hm hmJ hZ (norm_nonneg R) hU hweight h)

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_weak_native_rhs

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_projected_nonlinear_pair
