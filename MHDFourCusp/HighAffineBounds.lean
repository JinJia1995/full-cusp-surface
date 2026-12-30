import MHDFourCusp.HighAffineSample
import MHDFourCusp.HighLiftBounds

/-!
# Uniform error estimates back in the original graph coordinates

The constants in the graph comparison are uniform over the sample
family. The reference spacing varies with the sample, but all its
positive powers are bounded by the same geometric constant at every
fixed order. Only the inverse change in the weak variables costs
a negative power of the amplitude.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp
open MHD MHD.PressureWord
open Regional (planeProj)
open Cartesian (e)

variable {i : Family} {ρ L B : ℝ} {n : ℕ}

/-- At the two labels of the same physical point, compare the packed
states through order n and the two positions through order n+1. -/
structure JetDifference (c : Sample i ρ L B) (n : ℕ) (C : ℝ) : Prop where
  weighted : ∀ α : Word, α.length ≤ n →
    ‖convert c.ε (c.J c.p)
      (jet α (state c.f) c.target - jet α (planeState c.w ∘ planeProj) c.p)‖ ≤ C * c.ε^113
  packed : ∀ α : Word, α.length ≤ n →
    ‖jet α (state c.f) c.target - jet α (planeState c.w ∘ planeProj) c.p‖ ≤ C * c.ε^63
  position : ∀ α : Word, α.length ≤ n+1 →
    ‖jet α c.f.Φ c.target - jet α (c.w.Φ ∘ planeProj) c.p‖ ≤ C * c.ε^113

theorem undo_comparison {I : Type} (c : I → Sample i ρ L B)
    (hu : Entry.Jet e none (fun _ => 0) (fun _ => 0) (fun k => error n (c k).ε)
      n 0 n n (fun k => actualState (c k)) (fun k => planeStateScaled (c k)))
    (hΦ : Entry.Jet e none (fun _ => 0) (fun _ => 0) (fun k => error n (c k).ε)
      (n+1) 0 (n+1) (n+1) (fun k => actualHeight (c k)) (fun k => planeHeight (c k))) :
    ∃ C ≥ (1 : ℝ), ∀ k, JetDifference (c k) n C := by
  obtain ⟨A,hA,ha⟩ := jet_common hu
  obtain ⟨D,hD,hd⟩ := jet_common hΦ
  let X := A * price i ρ ^ n * max (price i ρ) (floor i)⁻¹
  let Y := D * price i ρ ^ (n+1)
  refine ⟨max 1 (max X Y),le_max_left _ _,fun k => ⟨?_,?_,?_⟩⟩
  · intro α hα
    have hw : A * price i ρ ^ n ≤ X := le_mul_of_one_le_right
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans (price_one i ρ)) _))
      ((price_one i ρ).trans (le_max_left _ _))
    refine (undo_weighted_at (c k) hA hα (ha α hα k)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (hw.trans ((le_max_left X Y).trans (le_max_right _ _))) (pow_pos (c k).pos _).le
  · intro α hα
    refine (undo_state_at (c k) hA hα (ha α hα k)).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left X Y).trans (le_max_right _ _))
      (pow_pos (c k).pos _).le
  intro α hα
  refine (undo_position_at (c k) hD hα (hd α hα k)).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right X Y).trans (le_max_right _ _))
    (pow_pos (c k).pos _).le

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
