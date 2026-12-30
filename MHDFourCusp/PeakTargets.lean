import MHDFourCusp.PeakSolve
import MHDFourCusp.PeakCorrection

/-!
# Four independent target times and the subspace needing no leading tilt
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def Balanced (d : Family → ℝ) : Prop :=
  (d .rightFast-d .leftFast)/fast b₀ = (d .rightSlow-d .leftSlow)/slow b₀

theorem same_onset {d : Family → ℝ} (h : Balanced d) :
    onset (d .rightFast) (d .rightSlow) = onset (d .leftFast) (d .leftSlow) := by
  have e := (div_eq_div_iff (fast_pos critical_mem).ne' (slow_pos critical_mem).ne').mp h
  unfold onset
  congr 1
  linarith only [e]

theorem subtract_shift {d : Family → ℝ} (h : Balanced d) :
    Balanced (fun i => d i-shift₀ i) := by
  have f : shift₀ .leftFast = shift₀ .rightFast := bump.shift_fast critical_mem rfl
  have s : shift₀ .leftSlow = shift₀ .rightSlow := bump.shift_slow critical_mem rfl
  simp only [Balanced,f,s,sub_sub_sub_cancel_right]
  exact h

theorem offset_formula (v u : ℝ → ℝ) (i : Family) :
    offset v u i = formula (μ i) (v i.sign) (u i.sign) := rfl

theorem targets (d : Family → ℝ) :
    ∃ (v u : ℝ → ℝ) (D : ℝ), (∀ i, offset v u i = D+d i) ∧
      (Balanced d → tilt v = 0) := by
  let R := onset (d .rightFast) (d .rightSlow)
  let S := onset (d .leftFast) (d .leftSlow)
  let D := max R S
  obtain ⟨vp,up,fp,sp,zp⟩ := solve_two _ _ D (le_max_left R S)
  obtain ⟨vn,un,fn,sn,zn⟩ := solve_two _ _ D (le_max_right R S)
  let v := fun x : ℝ => if x = 1 then vp else vn
  let u := fun x : ℝ => if x = 1 then up else un
  refine ⟨v,u,D,?_,?_⟩
  · intro i
    rw [offset_formula]
    cases i <;> norm_num [μ,Family.branch,Family.sign,v,u] <;> assumption
  · intro h
    have eq : R = S := same_onset h
    have p := zp (show D = R by unfold D; rw [eq,max_self])
    have n := zn (show D = S by unfold D; rw [eq,max_self])
    ext x
    simp [tilt,join,quadratic,v,p,n]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.same_onset
#print axioms MHDFourCusp.MHD.General.OnePeak.subtract_shift
#print axioms MHDFourCusp.MHD.General.OnePeak.offset_formula
#print axioms MHDFourCusp.MHD.General.OnePeak.targets
