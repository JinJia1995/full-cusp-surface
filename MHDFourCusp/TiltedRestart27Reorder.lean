import MHDFourCusp.TiltedMovingPacked

/-!
# The elapsed time, angle, label variables preserve the Cartesian norm

The input and output norms are both maximum norms. This identification
allows the upper bound on the closed angle cell to be used at its seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted
open Cusp Set Filter Topology
open FullSine (X)
open Divergence (dt)
open scoped ContDiff

def unroll (v : X) : Point := fun i =>
  Option.elim i v.1 (Fin.cases v.2.2 v.2.1)

theorem unroll_norm (v : X) : ‖unroll v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    cases i with
    | none => exact norm_fst_le v
    | some j =>
      cases j using Fin.cases with
      | zero => exact (norm_snd_le v.2).trans (norm_snd_le v)
      | succ k =>
        exact (norm_le_pi_norm v.2.1 k).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le (norm_le_pi_norm (unroll v) none)
    (max_le ?_ (norm_le_pi_norm (unroll v) (some 0)))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => norm_le_pi_norm (unroll v) (some i.succ))

def reorder : X ≃ₗᵢ[ℝ] Point where
  toFun := unroll
  invFun := fun x => (x none,(fun j : Fin 2 => x (some j.succ)),x (some 0))
  left_inv := by intro v; rfl
  right_inv := by
    intro x
    funext j
    cases j with
    | none => rfl
    | some j => cases j using Fin.cases <;> rfl
  map_add' := by
    intro v w
    funext j
    cases j with
    | none => rfl
    | some j => cases j using Fin.cases <;> rfl
  map_smul' := by
    intro c v
    funext j
    cases j with
    | none => rfl
    | some j => cases j using Fin.cases <;> rfl
  norm_map' := unroll_norm

theorem point_reordered (t₀ : ℝ) (v : X) :
    point t₀ v = reorder v + t₀ • dt := by
  change point t₀ v = unroll v + t₀ • dt
  funext j
  cases j with
  | none => simp [point,unroll,atLabel,dt,Cartesian.e,add_comm]
  | some j =>
    cases j using Fin.cases <;> simp [point,unroll,atLabel,dt,Cartesian.e]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_lift (t₀ : ℝ) (f : Point → E) (v : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (lift t₀ f) v‖ = ‖iteratedFDeriv ℝ n f (point t₀ v)‖ := by
  have id : lift t₀ f = (fun x => f (x+t₀ • dt)) ∘ reorder :=
    funext fun x => congrArg f (point_reordered t₀ x)
  rw [id,reorder.norm_iteratedFDeriv_comp_right,iteratedFDeriv_comp_add_right,point_reordered]

theorem word_norm {f : Point → E} {x : Point}
    (hf : ContDiffAt ℝ ∞ f x) (β : Word) :
    ‖jet β f x‖ ≤ ‖iteratedFDeriv ℝ β.length f x‖ := by
  induction β generalizing f with
  | nil => rw [List.length_nil,norm_iteratedFDeriv_zero]; exact le_rfl
  | cons i β ih =>
    rw [jet_cons,List.length_cons]
    have h := norm_iteratedFDeriv_clm_apply_const (c := Cartesian.e i) (n := β.length)
      (hf.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr (le_top (a := (β.length : ℕ∞))))
    have hi : ‖Cartesian.e i‖ = 1 :=
      (Pi.norm_single (G := fun _ : Index => ℝ) (i := i) 1).trans norm_one
    rw [norm_iteratedFDeriv_fderiv,hi,one_mul] at h
    exact (ih (step_smooth hf i)).trans h

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Lifted.norm_lift
