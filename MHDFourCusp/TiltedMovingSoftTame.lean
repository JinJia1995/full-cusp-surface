import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedMaterialWeak

/-!
# Recovery of the weak normalized jet and the time slot
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

theorem plain_weak_tame
    (q : Chart) (F : Point → Point) (x : Point) (N : ℕ) (m ε U : ℝ)
    (hm : 0 < m) (hmin : 0 < q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U)
    (h : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    Tame N m (plainSize q F ε N m x / (ε * Real.sqrt (q.J (F x)))) U
      (LowerMatrix.normalized ε ∘ state q ∘ F) x := by
  let z := state q ∘ F
  let J := q.J (F x)
  let S := plainSize q F ε N m x
  have hj : 0 < J := hmin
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
  have hp := (plain_geometry_and_state q F ε x hm hj.le hJ hβpos hβ).2
  have hq : m ^ power β * ‖jet β (LowerMatrix.normalized ε ∘ z) x‖ ≤ S / (ε * Real.sqrt J) := by
    apply (le_div_iff₀ hεJ).mpr
    calc
      _ = m ^ power β * (Real.sqrt J * (ε * ‖jet β (LowerMatrix.normalized ε ∘ z) x‖)) := by ring
      _ ≤ m ^ power β * (Real.sqrt J * ‖SmallDensity.scaled ε (pulledStateJet q F β x)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
      _ ≤ _ := hp
  exact hq.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hU (div_nonneg hS hεJ.le))

theorem time_input_at (q : Chart) (F : Point → Point) (x : Point)
    {α : Word} {i : Index} {N : ℕ} {m ε : ℝ}
    (hi : i ∈ α) (hN : α.length ≤ N)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmin : 0 ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let Y := fun y => ε • LowerMatrix.normalized ε (state q (F y))
    m ^ (power α + 3/10) * (Real.sqrt (q.J (F x)) *
      ‖timeMask (jet (α.erase i) (gradient Y) x)‖) ≤ plainSize q F ε N m x := by
  intro Y
  let β := none :: α.erase i
  have hβ : β.length ≤ N := (Recovery.removed hi rfl).1.le.trans hN
  have hY : Y = inputUnits ε ∘ state q ∘ F := by
    funext y
    change ε • LowerMatrix.normalized ε (state q (F y)) = inputUnits ε (state q (F y))
    rw [normalized_inputUnits ε he.ne',ContinuousLinearMap.smul_apply,smul_inv_smul₀ he.ne']
  have hs : ContDiffAt ℝ ∞ Y x := hY.symm ▸ (inputUnits ε).contDiff.contDiffAt.comp x hz
  have h₀ : ‖timeMask (jet (α.erase i) (gradient Y) x)‖ ≤ ‖jet β Y x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    cases j with
    | some j => simp [timeMask,Pi.single_apply]
    | none =>
      rw [timeMask,Pi.single_eq_same,jet_gradient hs,← jet_cons]
  have h₁ : ‖jet β Y x‖ ≤ ‖SmallDensity.scaled ε (pulledStateJet q F β x)‖ := by
    rw [hY]
    change ‖jet β (fun y => inputUnits ε ((state q ∘ F) y)) x‖ ≤ _
    rw [jet_linear hz]
    exact inputUnits_norm ε he.le he₁ _
  have h₂ := (plain_geometry_and_state q F ε x hm hmin
    hJ (by simp [β]) hβ).2
  have hi' := weaken hm hm₁ (shift_le hi none)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h₂
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₀.trans h₁)
    (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)).trans hi'

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.plain_weak_tame
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.time_input_at
