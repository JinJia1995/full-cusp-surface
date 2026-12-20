import CartesianAxes
import CellStrong

/-!
# Reading spatial data as spacetime traces

Extend a spatial function constantly in time. The projection takes each
spatial coordinate vector back to the corresponding vector of the cell.
The chain rule therefore preserves each ordered spatial derivative.
-/
namespace Cusp.Cartesian
open Set Chain Strip
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type*}

def spaceProj (n : ℕ) : Space n →L[ℝ] Point n :=
  ContinuousLinearMap.pi (φ := fun _ : Fin (n+1) => ℝ)
    (fun i => ContinuousLinearMap.proj (some i))

@[simp] theorem spaceProj_spatial (z : Point n) : spaceProj n (spatial n z) = z := rfl

def lift (g : Point n → E) : Space n → E := g ∘ spaceProj n

theorem lift_period {g : Point n → E} {v : Point n} (per : Function.Periodic g v) :
    Function.Periodic (lift g) (spatial n v) := by
  intro x
  simp only [lift,Function.comp_apply,map_add,spaceProj_spatial]
  exact per _

theorem lift_cell (g : Point n → E) (q₁ q₂ : Point n) (z : Icc q₁ q₂) :
    lift g (Reg.liftCell q₁ q₂ (SimpleWave.Axes.origin e none) (spatial n) 0 z) = g z.val := by
  simp only [Reg.liftCell,SimpleWave.Axes.origin,zero_smul,zero_add,
    lift,Function.comp_apply,spaceProj_spatial]

theorem spatial_letters (N : ℕ) (β : List (Index n)) (hβ : β ∈ Cell.spatialWords none N) :
    ∃ α : List (Fin (n+1)), α.length ≤ N ∧ β = α.map some := by
  rw [Cell.mem_spatialWords] at hβ
  induction β with
  | nil => exact ⟨[],Nat.zero_le _,rfl⟩
  | cons i β ih =>
    cases i with
    | none => exact (hβ.2 (List.mem_cons_self)).elim
    | some i =>
      obtain ⟨α,_,eq⟩ := ih ⟨(Nat.le_succ β.length).trans hβ.1,
        fun h => hβ.2 (List.mem_cons.mpr (Or.inr h))⟩
      refine ⟨i :: α,?_,by rw [eq,List.map_cons]⟩
      simpa only [eq,List.length_cons,List.length_map] using hβ.1

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Point n → E}

theorem lift_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lift g) :=
  hg.comp (spaceProj n).contDiff

theorem directional_lift (hg : ContDiff ℝ ∞ g) (i : Fin (n+1)) :
    directional e (some i) (lift g) =
      lift (directional (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) i g) := by
  funext x
  have dg := (hg.differentiable (by simp)) (spaceProj n x)
  rw [directional,lift,fderiv_comp x dg (spaceProj n).differentiableAt,
    (spaceProj n).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,
    ← spatial_single,spaceProj_spatial]
  rfl

theorem mixed_lift (hg : ContDiff ℝ ∞ g) (α : List (Fin (n+1))) :
    mixed e (α.map some) (lift g) =
      lift (mixed (fun i : Fin (n+1) => (Pi.single i 1 : Point n)) α g) := by
  induction α generalizing g with
  | nil => rfl
  | cons i α ih =>
    rw [List.map_cons,mixed_cons,mixed_cons,directional_lift hg i]
    exact ih ((contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const)

end
end Cusp.Cartesian
