import MHDFourCusp.TiltedMovingTilt

/-!
# Small tilt after lifting the physical pressure coordinate
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart Axis dy D)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab)
open scoped ContDiff
variable {ε : ℝ} {q₀ : Chart}

theorem tilt_entry_of_words (t₀ : ℝ) (v : X) (sm : ContDiffAt ℝ ∞ q₀.Φ (point t₀ v))
    (compare : ∀ α : Word, α.length ≤ 11 →
      ‖jet α (tilt q₀) (point t₀ v)‖ ≤ ε^110) (n : ℕ) (hn : n ≤ 11) :
    ‖iteratedFDeriv ℝ n (lift t₀ (tilt q₀)) v‖ ≤ tiltPrice*ε^110 := by
  let U := _root_.interior {x | ContDiffAt ℝ n (tilt q₀) x}
  have op : IsOpen U := isOpen_interior
  have smn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))
  have atV : point t₀ v ∈ U := mem_interior_iff_mem_nhds.mpr
    (((tilt_smooth sm).of_le smn).eventually (by simp))
  have reg : ContDiffOn ℝ n (tilt q₀) U :=
    fun x hx => (show ContDiffAt ℝ n (tilt q₀) x from interior_subset hx).contDiffWithinAt
  have pre := op.preimage (point_smooth t₀).continuous
  have mem : v ∈ point t₀ ⁻¹' U := atV
  have bound := norm_iteratedFDerivWithin_comp_le (C := 4^11*ε^110) (D := 1+‖axes‖)
    reg ((point_smooth t₀).of_le smn).contDiffOn (le_refl (n : WithTop ℕ∞))
    op.uniqueDiffOn pre.uniqueDiffOn (mapsTo_preimage (point t₀) U) mem
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j op atV]
      refine (iterated_norm_of_cartesian_words (by positivity : 0 ≤ ε^110)
        (tilt_smooth sm) j (fun β hβ => compare β
          (hβ.trans_le (hj.trans hn)))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (hj.trans hn)) (by positivity))
    (fun j hj _ => by
      rw [iteratedFDerivWithin_of_isOpen j pre mem]
      exact point_bound _ _ j hj)
  rw [iteratedFDerivWithin_of_isOpen n pre mem] at bound
  apply bound.trans
  unfold tiltPrice
  rw [show ((11:ℕ).factorial : ℝ)*4^11*(1+‖axes‖)^11*ε^110 =
      ((11:ℕ).factorial : ℝ)*(4^11*ε^110)*(1+‖axes‖)^11 by ring]
  have fac : (n.factorial : ℝ) ≤ (11:ℕ).factorial := by exact_mod_cast Nat.factorial_le hn
  have ha : 1 ≤ 1+‖axes‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right fac (by positivity))
    (pow_le_pow_right₀ ha hn) (by positivity) (by positivity)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted.tilt_entry_of_words
