import MHDFourCusp.RestartIteration

/-!
# The first step from a localized three-dimensional perturbation

Only the initial trace is prescribed. The time-independent lift below
is used to identify the ordered words at t = 0. It is never required
to solve the evolution equations.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

structure Localized (ξ : Space → State) : Prop where
  smooth : ContDiff ℝ ∞ ξ
  periods : GraphStep.Periods ξ
  tail : ∃ D, ∀ z : Space, D ≤ |z 0| → ξ z = 0

theorem Localized.datum_smooth (h : Localized ξ) (ε : ℝ) : ContDiff ℝ ∞ (datum ε ξ) :=
  (contDiff_const.add (contDiff_const.smul
    (profile_smooth.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff))).add
    h.smooth

theorem Localized.datum_periods (h : Localized ξ) (ε : ℝ) : GraphStep.Periods (datum ε ξ) := by
  intro i z
  rw [datum,datum,h.periods i z]
  simp [Pi.single_apply]

theorem Localized.datum_tail (h : Localized ξ) (ε : ℝ) :
    ∃ D, ∀ z : Space, D ≤ |z 0| → datum ε ξ z = rest := by
  obtain ⟨D,hD⟩ := h.tail
  refine ⟨max 1 D,fun z hz => ?_⟩
  rw [datum,data,profile_outside (max_le_iff.mp hz).1,hD z (max_le_iff.mp hz).2,
    smul_zero,add_zero,add_zero]

def frozen (g : Space → State) : Field := g ∘ Cartesian.spaceProj 2

theorem frozen_periodic (h : GraphStep.Periods g) : periodic (frozen g) := by
  intro i z
  have he : Cartesian.spaceProj 2 (vec (.y i)) = Pi.single i.succ 1 := by
    ext j
    simp [Cartesian.spaceProj,vec,Cartesian.e,Pi.single_apply]
  simp only [frozen,Function.comp_apply,map_add,map_smul,he,h i _]

theorem frozen_initial (g : Space → State) (z : Space) : frozen g (event 0 z) = g z := by
  simp [frozen,event]

theorem initial_one (hR : ContDiff ℝ ∞ R) (hv : ContDiff ℝ ∞ V)
    (h : Six.PhysicalEnergy R 0 V B) (hk : k ≤ 6) (α : Word k) :
    IntegrableOn (fun z => ‖cylinderJet (List.ofFn α) (initial V - fun _ => rest) z‖^2) cylinder ∧
      (∫ z in cylinder, ‖cylinderJet (List.ofFn α) (initial V - fun _ => rest) z‖^2) ≤ B := by
  have he : initial V - (fun _ => rest) = restrictGraph R 0 (V - fun _ => rest) := by
    rw [initial_zero]; rfl
  rw [he,initial_jet (W := V - fun _ => rest) hR (fun _ => hv.contDiffAt.sub contDiffAt_const)]
  have hx : IntegrableOn (square R 0 (spaceJet α (V - fun _ => rest))) cylinder ∧
      normSq R 0 (spaceJet α (V - fun _ => rest)) ≤ B := by
    cases k with
    | zero => rw [spaceJet_zero]; exact h.base
    | succ k =>
      rw [spaceJet_sub_background α (by omega)]
      exact h.spatial _ (by omega) hk α
  exact hx

theorem physical_initial (hR : ContDiff ℝ ∞ R) (hv : ContDiff ℝ ∞ V)
    (h : Six.PhysicalEnergy R 0 V B) :
    GraphStep.Six (initial V - fun _ => rest) B := by
  intro α ha
  simpa only [List.ofFn_get] using initial_one hR hv h ha α.get


theorem initial_control (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (hr : Roof ε T R) (he : ε ≤ 1) (ref : Reference N ε B m L n T U τ x)
    (loc : Localized ξ) (small : SmallData N P ε ξ) :
    (∀ z, ‖datum ε ξ z - rest‖ ≤ 8*ε^P + L*ε) ∧
      ∃ A : ℝ, GraphStep.Six (datum ε ξ - fun _ => rest) A := by
  have hp := h.formation.endpoints.separation.positive
  let V := frozen (datum ε ξ)
  have hv : ContDiff ℝ ∞ V := (loc.datum_smooth ε).comp (Cartesian.spaceProj 2).contDiff
  have per : periodic V := frozen_periodic (loc.datum_periods ε)
  have init : Perturbed ε V ξ := frozen_initial _
  have eq := init.initial_eq h.formation.regular
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hw (z) (hy : z ∈ cylinder) :
      ContDiffAt ℝ ∞ (V-planeLift U) (push R (event 0 z)) :=
    hv.contDiffAt.sub (ref_smooth hp h.formation.regular hr.toInterior ht 0 hz z hy)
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
    have hy : V y = datum ε ξ z := by
      dsimp [y,V]
      rw [push_event,zero_mul,frozen_initial]
    rw [← hy]
    exact (norm_sub_le_norm_sub_add_norm_sub (V y) (planeLift U y) rest).trans
      (add_le_add ha (ref.state _ (hr.below hp ht (hr.toRegion.closed hz z))))
  · obtain ⟨f,hf,hm⟩ := ref_majorant h he ref hr
    have hi' := physical_initial hr.smooth_all hv (restart_energy hN h hr hv hz hf (hm 0 hz) hi hb)
    have h₀ : initial V = datum ε ξ := funext (frozen_initial _)
    rw [h₀] at hi'
    exact ⟨_,hi'⟩

end MHDFourCusp.MHD.CartesianEnergy
end
