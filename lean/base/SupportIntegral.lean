import WeakSupport

/-!
# Computing the size of the initial data on their support

The two cells have identical transverse faces. The larger cell differs
from the prescribed support cell only where the weak derivatives vanish
almost everywhere. Thus the size of a datum is independent of the extra
room used for finite propagation.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J : List (Fin (n+1)) → Point n → E}

theorem WeakPerturbation.support_integral (data : WeakPerturbation N period P D₀ J)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1)
    (l r : ℝ) (hl : l < P-D₀) (hr : P+D₀ < r) :
    (∫ x in Icc (Fin.cases l (fun _ : Fin n => (0 : ℝ)) : Point n)
      (Fin.cases r period), ‖J α x‖^2) =
    ∫ x in Icc (Fin.cases (P-D₀) (fun _ : Fin n => (0 : ℝ)) : Point n)
      (Fin.cases (P+D₀) period), ‖J α x‖^2 := by
  classical
  let L : ℝ → Point n := fun a => Fin.cases a (fun _ => 0)
  let U : ℝ → Point n := fun b => Fin.cases b period
  have sub : Icc (L (P-D₀)) (U (P+D₀)) ⊆ Icc (L l) (U r) := by
    apply Icc_subset_Icc
    · intro i
      cases i using Fin.cases with
      | zero => exact hl.le
      | succ _ => exact le_rfl
    · intro i
      cases i using Fin.cases with
      | zero => exact hr.le
      | succ _ => exact le_rfl
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [data.outside_derivative α hα] with x out
  by_cases small : x ∈ Icc (L (P-D₀)) (U (P+D₀))
  · rw [indicator_of_mem (sub small),indicator_of_mem small]
  rw [indicator_of_not_mem small]
  by_cases big : x ∈ Icc (L l) (U r)
  · have far : D₀ ≤ |x 0-P| := by
      by_contra! near
      obtain ⟨left,right⟩ := abs_lt.mp near
      apply small
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact (show P-D₀ ≤ x 0 by linarith only [left])
        | succ i => exact big.1 i.succ
      · intro i
        cases i using Fin.cases with
        | zero => exact (show x 0 ≤ P+D₀ by linarith only [right])
        | succ i => exact big.2 i.succ
    rw [indicator_of_mem big,out far,norm_zero]
    norm_num
  · rw [indicator_of_not_mem big]

end Cusp.Cartesian
