import MHDFourCusp.TiltedChartTrial

/-!
# Spacing words at a physical entrance

A plane comparison controls the angular words without any smoothness
assumption on the reference profile: its normal derivative is invariant
under every transverse translation. This also applies to Lean's total
derivative at points where the profile is not differentiable.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp
open PressureRows (Chart db dy)

structure EntryWords (q : Chart) (x : Point) (A E : ℝ) : Prop where
  ordinary : ∀ β : Word, β.length ≤ 2 → |jet β q.J x| ≤ A
  angles : ∀ j : Fin 2, ∀ β : Word, β.length ≤ 2 →
    |jet β (step (some j.succ) q.J) x| ≤ E

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem plane_angle_zero (π : Point →L[ℝ] F) (hπ : ∀ j : Fin 2, π (dy j) = 0)
    (f : F → ℝ) (j : Fin 2) :
    step (some j.succ) (step (some 0) (f ∘ π)) = fun _ => 0 := by
  let h := step (some 0) (f ∘ π)
  have inv (r : ℝ) : Function.Periodic h (r • dy j) := by
    have per : Function.Periodic (f ∘ π) (r • dy j) := by
      intro x
      simp only [Function.comp_apply,map_add,map_smul,hπ,smul_zero,add_zero]
    intro x
    change fderiv ℝ (f ∘ π) (x + r • dy j) db = fderiv ℝ (f ∘ π) x db
    rw [← fderiv_comp_add_right (r • dy j),funext per]
  funext x
  change fderiv ℝ h x (dy j) = 0
  by_cases hd : DifferentiableAt ℝ h x
  · let line := fun r : ℝ => x + r • dy j
    have dline : HasDerivAt line (dy j) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (dy j)).const_add x
    have base : line 0 = x := by simp [line]
    have diff : DifferentiableAt ℝ h (line 0) := by rw [base]; exact hd
    have deriv := diff.hasFDerivAt.comp_hasDerivAt 0 dline
    have eq : h ∘ line = fun _ => h x := funext fun r => inv r x
    rw [eq,base] at deriv
    exact deriv.unique (hasDerivAt_const (0 : ℝ) (h x))
  · rw [fderiv_zero_of_not_differentiableAt hd,ContinuousLinearMap.zero_apply]

/-- Use only the two position estimates for the actual and plane charts.
The comparison point need not be the actual label. -/
theorem EntryWords.of_comparison {q : Chart} {x : Point} {A ε : ℝ} {n : ℕ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hn : 3 ≤ n)
    (π : Point →L[ℝ] F) (hπ : ∀ j : Fin 2, π (dy j) = 0) (f : F → ℝ) (p : Point)
    (ordinary : ∀ α : Word, α.length ≤ n+1 → 0 < α.length → |jet α q.Φ x| ≤ A)
    (compare : ∀ α : Word, α.length ≤ n+1 →
      ‖jet α q.Φ x - jet α (f ∘ π) p‖ ≤ ε^110) :
    EntryWords q x A (1*ε^53) := by
  constructor
  · intro β hβ
    exact ordinary (some 0 :: β) (by rw [List.length_cons]; omega) (by simp)
  intro j β hβ
  have bound := compare (some 0 :: some j.succ :: β) (by simp only [List.length_cons]; omega)
  simp only [jet_cons,plane_angle_zero π hπ f j,jet_zero,sub_zero,Real.norm_eq_abs] at bound
  rw [one_mul]
  exact bound.trans (pow_le_pow_of_le_one he.le he₁ (by decide))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.EntryWords.of_comparison
