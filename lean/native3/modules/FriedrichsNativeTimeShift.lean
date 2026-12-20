import FriedrichsActualFinitePatch

namespace Cusp.LocalConstruction
open Set Strip Cusp.Cartesian
open scoped ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeShift (s : ℝ) (x : Space 2) : Space 2 := x - s • e (none : Index 2)

@[simp] theorem timeShift_time (s : ℝ) (x : Space 2) :
    time 2 (timeShift s x) = time 2 x - s := by simp [timeShift,time,e]

@[simp] theorem timeShift_some (s : ℝ) (x : Space 2) (i : Fin 3) :
    timeShift s x (some i) = x (some i) := by simp [timeShift,e]

/-- Time translation and globally smooth extension of a genuine
cylinder solution. The extended representative agrees on the closed
smaller strip; only there is its equation asserted. -/
theorem cylinder_solution_native_at {p q : ℝ} (period : Fin 2 → ℝ)
    (hp : p = period 0) (hq : q = period 1)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (V : ℝ × Cylinder3 p q → E) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (hs : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) (Ioo (-τ) τ ×ˢ univ))
    (hE : ∀ t ∈ Ioo (-τ) τ, ∀ y : Point 2,
      let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
      fderiv ℝ g (t,y) (1,0) +
        ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y))
          (fderiv ℝ g (t,y) (0,Pi.single j 1)) = 0) :
    ∃ U : Space 2 → E, ContDiff ℝ ∞ U ∧
      (∀ j : Fin 2, Function.Periodic U (period j • e (some j.succ))) ∧
      (∀ x, time 2 x ∈ Icc (s-τ/4) (s+τ/4) →
        U x = V (time 2 x - s,cover3 (fun j => x (some j)))) ∧
      (∀ x, time 2 x ∈ Ioo (s-τ/4) (s+τ/4) → equation A D U x) := by
  obtain ⟨U,hU,hPer,hVal,hEq⟩ := cylinder_solution_native period hp hq A D V hτ hs hE
  let W := U ∘ timeShift s
  have hShift : ContDiff ℝ ∞ (timeShift s) := contDiff_id.sub contDiff_const
  refine ⟨W,hU.comp hShift,?_,?_,?_⟩
  · intro j x
    have hh : timeShift s (x + period j • e (some j.succ)) =
        timeShift s x + period j • e (some j.succ) := by unfold timeShift; abel
    exact (congrArg U hh).trans (hPer j _)
  · intro x hx
    have ht : time 2 (timeShift s x) ∈ Icc (-(τ/4)) (τ/4) := by
      rw [timeShift_time]
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    simpa only [timeShift_time,timeShift_some] using hVal (timeShift s x) ht
  · intro x hx
    have ht : time 2 (timeShift s x) ∈ Ioo (-(τ/4)) (τ/4) := by
      rw [timeShift_time]
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hd : HasFDerivAt (timeShift s) (ContinuousLinearMap.id ℝ (Space 2)) x :=
      (hasFDerivAt_id x).sub_const _
    have hW := ((hU.differentiable (by simp) _).hasFDerivAt.comp x hd).fderiv
    simpa only [equation,W,Function.comp_apply,hW,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hEq (timeShift s x) ht

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_solution_native_at
