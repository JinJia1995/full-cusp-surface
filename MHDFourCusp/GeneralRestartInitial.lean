import MHDFourCusp.GeneralRestartEnergy
import MHDFourCusp.GeneralInitial
import MHDFourCusp.RestartSeed

/-!
# The actual perturbed trace provides the six-derivative seed
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}

theorem compact_tail (hφ : PlaneProfile φ) (loc : Localized ξ) (β ε : ℝ) :
    ∃ D, ∀ z : Space, D ≤ |z 0| → General.datum β φ ε ξ z = background β := by
  obtain ⟨A,_,ha⟩ := support_radius hφ
  obtain ⟨D,hd⟩ := loc.tail
  refine ⟨max (A+1) D,fun z hz => ?_⟩
  rw [General.datum,General.data,ha _ ((lt_add_one A).trans_le (max_le_iff.mp hz).1),
    hd z (max_le_iff.mp hz).2,smul_zero,add_zero,add_zero]

theorem initial_piece (hR : ContDiff ℝ ∞ R) (hv : ContDiff ℝ ∞ V)
    (h : Six.Centered.PhysicalEnergy (background β) R 0 V B) (hk : k ≤ 6) (α : Word k) :
    IntegrableOn (fun z => ‖cylinderJet (List.ofFn α) (initial V - fun _ => background β) z‖^2) cylinder ∧
      (∫ z in cylinder, ‖cylinderJet (List.ofFn α) (initial V - fun _ => background β) z‖^2) ≤ B := by
  have he : initial V - (fun _ => background β) = restrictGraph R 0 (V - fun _ => background β) := by
    rw [initial_zero]; rfl
  rw [he,initial_jet (W := V - fun _ => background β) hR (fun _ => hv.contDiffAt.sub contDiffAt_const)]
  have hx : IntegrableOn (square R 0 (spaceJet α (V - fun _ => background β))) cylinder ∧
      normSq R 0 (spaceJet α (V - fun _ => background β)) ≤ B := by
    cases k with
    | zero => rw [spaceJet_zero]; exact h.base
    | succ k =>
      rw [spaceJet_sub_background α (by omega)]
      exact h.spatial _ (by omega) hk α
  exact hx

theorem initial_graph (hR : ContDiff ℝ ∞ R) (hv : ContDiff ℝ ∞ V)
    (h : Six.Centered.PhysicalEnergy (background β) R 0 V B) :
    GraphStep.Six (initial V - fun _ => background β) B := by
  intro α ha
  simpa only [List.ofFn_get] using initial_piece hR hv h ha α.get


theorem initial_control (hN : 6 ≤ N) (hG : ∀ y, G y ≤ d.L/ε)
    (hφ : PlaneProfile φ)
    (hr : Roof ε G R) (ref : General.Reference N n β φ ε B L d τ G T U)
    (loc : Localized ξ) (small : SmallData N P ε ξ) :
    (∀ z, ‖General.datum β φ ε ξ z - background β‖ ≤ 8*ε^P + L*ε) ∧
      ∃ A : ℝ, GraphStep.Six (General.datum β φ ε ξ - fun _ => background β) A := by
  have hp := ref.amplitude.1
  let V := frozen (General.datum β φ ε ξ)
  have hv : ContDiff ℝ ∞ V := (datum_smooth hφ β ε loc.smooth).comp (Cartesian.spaceProj 2).contDiff
  have per : periodic V := frozen_periodic (datum_periodic loc.periods β φ ε)
  have init : Starts β φ ε V ξ := frozen_initial _
  have eq := init.initial_eq ref.regular
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hw (z) (hy : z ∈ CartesianEnergy.cylinder) :
      ContDiffAt ℝ ∞ (V-planeLift U) (push R (event 0 z)) :=
    hv.contDiffAt.sub (lift_smooth ref hr.toInterior ht 0 hz z hy)
  have de := initial_density hr.smooth_all (per.sub (plane_periodic U)) hw N
  rw [eq] at de
  have hi : IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder := de.symm ▸ small.1
  have hb : energy R 0 (raw N (V-planeLift U)) ≤ ε^(2*P) := by
    rw [energy,de]; exact small.2
  constructor
  · intro z
    have hx := initial_sup hr.smooth_all (per.sub (plane_periodic U)) hw hi
      (by omega : 0+3 ≤ N) (fun _ => 0) z
    rw [spaceJet_zero,Pi.sub_apply] at hx
    let y := push R (event 0 z)
    have ha : ‖V y - planeLift U y‖ ≤ 8*ε^P := by
      apply le_of_sq_le_sq _ (by positivity)
      refine hx.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 64)).trans ?_)
      rw [Nat.mul_comm 2 P,pow_mul]; exact le_of_eq (by ring)
    have hy : V y = General.datum β φ ε ξ z := by
      dsimp [y,V]
      rw [push_event,zero_mul,frozen_initial]
    rw [← hy]
    exact (norm_sub_le_norm_sub_add_norm_sub (V y) (planeLift U y) (background β)).trans
      (add_le_add ha (ref.state _ (closed_buf hr ht (hr.toRegion.closed hz z))).small)
  · obtain ⟨f,hf,hm⟩ := reference_majorant ref hG hr
    have hi' := initial_graph hr.smooth_all hv (stage_energy hN ref hr hv hz hf (hm 0 hz) hi hb)
    have h₀ : initial V = General.datum β φ ε ξ := funext (frozen_initial _)
    rw [h₀] at hi'
    exact ⟨_,hi'⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.compact_tail
#print axioms MHDFourCusp.MHD.General.Comparison.initial_piece
#print axioms MHDFourCusp.MHD.General.Comparison.initial_graph
#print axioms MHDFourCusp.MHD.General.Comparison.initial_control
