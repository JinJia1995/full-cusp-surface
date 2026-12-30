import MHDFourCusp.HighAffineUndo
import MHDFourCusp.HighLiftCenters

/-!
# Comparison at two pressure labels corresponding to one physical point

The actual graph and the reference graph generally have different
pressure labels at the common physical anchor. After undoing the
dilation we retain the centers of the two jets separately. Their
undifferentiated positions agree exactly.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional (planeProj)
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ} {n : ℕ} {α : Word} {C : ℝ}

theorem reference_state_smooth (c : Sample i ρ L B) :
    ContDiffAt ℝ ∞ (planeState c.w ∘ planeProj) c.p := by
  have hs : ContDiffAt ℝ ∞ (planeState c.w) (planeProj c.p) := by
    rw [c.proj]
    have hz := (c.w.smooth_Z c.v c.box).contDiffAt c.inside
    have hj := (c.w.smooth_J c.v c.box).contDiffAt c.inside
    have hv := (c.w.smooth_V c.v c.box).contDiffAt c.inside
    exact hz.prodMk ((hj.prodMk contDiffAt_const).prodMk (hv.prodMk contDiffAt_const))
  exact hs.comp c.p planeProj.contDiff.contDiffAt

theorem reference_position_smooth (c : Sample i ρ L B) :
    ContDiffAt ℝ ∞ (c.w.Φ ∘ planeProj) c.p := by
  have hs : ContDiffAt ℝ ∞ c.w.Φ (planeProj c.p) := by
    rw [c.proj]
    exact (c.w.smooth_Φ c.v c.box).contDiffAt c.inside
  exact hs.comp c.p planeProj.contDiff.contDiffAt

theorem position_anchor (c : Sample i ρ L B) :
    c.f.Φ c.target = (c.w.Φ ∘ planeProj) c.p := by
  rw [← c.f.graph_label,c.graph,Sample.G,map_add,map_smul,PressureRows.label_b,
    smul_eq_mul,mul_one,add_sub_cancel]
  rfl

theorem undo_weighted_at (c : Sample i ρ L B) (hC : 0 ≤ C) (hα : α.length ≤ n)
    (h : ‖jet α (actualState c) 0 - jet α (planeStateScaled c) 0‖ ≤ C * |error n c.ε|) :
    ‖convert c.ε (c.J c.p)
      (jet α (state c.f) c.target - jet α (planeState c.w ∘ planeProj) c.p)‖ ≤
      C * price i ρ ^ n * c.ε^113 := by
  have hj : c.J c.p ≤ price i ρ := by rw [Sample.J,c.proj]; exact c.J_bounds.2
  exact undo_jet_weighted c.point.packed (reference_state_smooth c) c.pos c.small
    c.J_pos (price_one i ρ) hj hC hα h

theorem undo_state_at (c : Sample i ρ L B) (hC : 0 ≤ C) (hα : α.length ≤ n)
    (h : ‖jet α (actualState c) 0 - jet α (planeStateScaled c) 0‖ ≤ C * |error n c.ε|) :
    ‖jet α (state c.f) c.target - jet α (planeState c.w ∘ planeProj) c.p‖ ≤
      C * price i ρ ^ n * max (price i ρ) (floor i)⁻¹ * c.ε^63 := by
  have hj : c.J c.p ≤ price i ρ := by rw [Sample.J,c.proj]; exact c.J_bounds.2
  exact undo_jet_state c.point.packed (reference_state_smooth c) c.pos c.small
    (floor_pos i) (price_one i ρ) c.J_lower hj hC hα h

theorem undo_position_at (c : Sample i ρ L B) (hC : 0 ≤ C) (hα : α.length ≤ n+1)
    (h : ‖jet α (actualHeight c) 0 - jet α (planeHeight c) 0‖ ≤ C * |error n c.ε|) :
    ‖jet α c.f.Φ c.target - jet α (c.w.Φ ∘ planeProj) c.p‖ ≤
      C * price i ρ ^ (n+1) * c.ε^113 := by
  by_cases hp : 0 < α.length
  · have hj : c.J c.p ≤ price i ρ := by rw [Sample.J,c.proj]; exact c.J_bounds.2
    exact undo_jet_position c.point.graph (reference_position_smooth c) c.pos c.small
      c.J_pos (price_one i ρ) hj hC hα hp h
  have hnil : α = [] := List.length_eq_zero_iff.mp (by omega)
  subst α
  change ‖c.f.Φ c.target - (c.w.Φ ∘ planeProj) c.p‖ ≤ _
  rw [position_anchor,sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans (price_one i ρ)) _))
    (pow_pos c.pos _).le

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
