import MHDFourCusp.SmallChangeRange

/-!
# Chain rule in the two reduced sets of variables

Only the reduced derivative enters the operator norm bound. Multiplying
the result by a constant scalar accounts for the change of eigenvector
and the change of drift.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallChange
open Cusp Top
open PressureRows (Eigen Chart)
open PressureEnergy (Dir partialD)
open SmallCoefficient (Low)
open scoped ContDiff

variable {e : Eigen} {q : Chart} {x : Point} {ε D P t r s : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Q → E}

/-- The directional derivative satisfies the same bound even if the
original spacing derivative is much larger than D r. -/
theorem chain (h : Smooth q x) (hr : 0 ≤ r)
    (hg : ∀ i, ‖reduce t (gradient (state q) x i)‖ ≤ D * r)
    (hf : ContDiffAt ℝ ∞ f (reduce t (state q x)))
    (hp : ‖fderiv ℝ f (reduce t (state q x))‖ * D ≤ P) (j : Dir) :
    ‖partialD j (fun y => f (reduce t (state q y))) x‖ ≤ P * r := by
  have ha := hf.differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (f ∘ reduce t) (state q x) :=
    ha.comp _ (reduce t).differentiableAt
  change ‖partialD j ((f ∘ reduce t) ∘ state q) x‖ ≤ _
  rw [h.partial_comp hb,fderiv_comp _ ha (reduce t).differentiableAt,
    (reduce t).fderiv,ContinuousLinearMap.comp_apply]
  refine ((fderiv ℝ f _).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hr

theorem chain_smul (h : Smooth q x) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hg : ∀ i, ‖reduce t (gradient (state q) x i)‖ ≤ D * r)
    (hf : ContDiffAt ℝ ∞ f (reduce t (state q x)))
    (hp : ‖fderiv ℝ f (reduce t (state q x))‖ * D ≤ P) (j : Dir) :
    ‖partialD j (fun y => s • f (reduce t (state q y))) x‖ ≤ s * (P * r) := by
  have hd : DifferentiableAt ℝ (fun y => f (reduce t (state q y))) x :=
    (hf.differentiableAt (by simp)).comp x
      ((reduce t).differentiableAt.comp x (h.packed.differentiableAt (by simp)))
  have hc := chain h hr hg hf hp j
  rw [PressureEnergy.partial_eq hd] at hc
  have he := hd.hasFDerivAt.const_smul s
  rw [PressureEnergy.partial_eq he.differentiableAt,he.fderiv,
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left hc hs

theorem spacing (h : Smooth q x) (j : Dir) :
    Top.dJ q x j = (gradient (state q) x (index j)).2.1.1 :=
  congrArg Column.Data.j (column_diff (h.packed.differentiableAt (by simp)) j)

theorem nonlabel {j : Dir} (hj : j ≠ .a) : index j ≠ normalIndex := by
  cases j with
  | t => exact fun h => Option.noConfusion h
  | a => exact False.elim (hj rfl)
  | y i =>
    change some i.succ ≠ some (0 : Fin 3)
    simp

theorem weak_variation (h : Smooth q x) (low : Low q x ε D) (j : Dir) :
    ‖((base q).change x j).V‖ ≤ D * ε^2 := by
  have hv : ((base q).change x j).V = (gradient (state q) x (index j)).2.2.1 :=
    congrArg Column.Data.v (column_diff (h.packed.differentiableAt (by simp)) j)
  rw [hv]
  exact (norm_fst_le _).trans (low.weak _)

end MHDFourCusp.MHD.PressureWord.SmallChange
end
