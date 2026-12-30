import MHDFourCusp.TiltedInteriorActualEstimate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)
open scoped ContDiff

theorem inputUnits_norm (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (w : Q) :
    ‖inputUnits ε w‖ ≤ ‖SmallDensity.scaled ε w‖ := by
  have hh := centralInput_norm ε he he₁ (fun _ => w) (none : Index)
  rwa [← gradientUnits_central,gradientUnits_apply] at hh

theorem normalized_inputUnits (ε : ℝ) (he : ε ≠ 0) (w : Q) :
    LowerMatrix.normalized ε w = (ε⁻¹ • inputUnits ε) w := by
  rcases w with ⟨u,k,b⟩
  simp [LowerMatrix.normalized,Prod.smul_mk,smul_smul,he]

/-- The high normalized state jets come from the same physical packed
density. The only input from the low-order bootstrap is the indicated
supremum of the normalized state, not a bound on the interior error. -/
theorem normalized_state_tame
    (q : Chart) (F : Point → Point) (x : Point) (N : ℕ) (m ε U : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U)
    (h : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    Tame N m (pulledScaledSize q F ε N m x / (ε * Real.sqrt (q.J (F x)))) U
      (LowerMatrix.normalized ε ∘ state q ∘ F) x := by
  let z := state q ∘ F
  let J := q.J (F x)
  let S := pulledScaledSize q F ε N m x
  have hj : 0 < J := hm.trans_le hmin
  have hεJ : 0 < ε * Real.sqrt J := mul_pos he (Real.sqrt_pos_of_pos hj)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  intro β hβ
  refine ⟨hLow β hβ,?_⟩
  intro hβpos
  have hunit : (LowerMatrix.normalized ε ∘ z) = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
    funext fun y => normalized_inputUnits ε he.ne' (z y)
  have hu : ε * ‖jet β (LowerMatrix.normalized ε ∘ z) x‖ ≤
      ‖SmallDensity.scaled ε (pulledStateJet q F β x)‖ := by
    rw [hunit,jet_linear h (ε⁻¹ • inputUnits ε), ContinuousLinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr he.le),← mul_assoc,
      mul_inv_cancel₀ he.ne',one_mul]
    exact inputUnits_norm ε he.le he₁ _
  have hp := (pulled_scaled_geometry_and_state q F ε x hm hj.le hJ hβpos hβ).2
  have hq : m ^ power β * ‖jet β (LowerMatrix.normalized ε ∘ z) x‖ ≤ S / (ε * Real.sqrt J) := by
    apply (le_div_iff₀ hεJ).mpr
    calc
      _ = m ^ power β * (Real.sqrt J * (ε * ‖jet β (LowerMatrix.normalized ε ∘ z) x‖)) := by ring
      _ ≤ m ^ power β * (Real.sqrt J * ‖SmallDensity.scaled ε (pulledStateJet q F β x)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
      _ ≤ _ := hp
  exact hq.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hU (div_nonneg hS hεJ.le))

theorem tame_const_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Point → E) (x : Point) (N : ℕ) (m T U ε : ℝ) (hm : 0 < m) (he : 0 ≤ ε)
    (hz : ContDiffAt ℝ ∞ z x) (ht : Tame N m T U z x) :
    Tame N m T (ε*U) (fun y => ε • z y) x := by
  intro β hβ
  have hj : jet β (fun y => ε • z y) x = ε • jet β z x :=
    jet_linear hz (ε • ContinuousLinearMap.id ℝ E) β
  rw [hj,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  have h := ht β hβ
  constructor
  · intro hs
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.sup hs) he
  · intro hs
    rw [mul_left_comm,mul_assoc ε U T]
    exact mul_le_mul_of_nonneg_left (h.high hs) he

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.normalized_state_tame
