import MHDFourCusp.PressureTop
import MHDFourCusp.ConeSpeed

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart)
open PressureEnergy (Dir)

theorem transverse_current_le (q : Chart) (α : Word) (x : Point)
    (hu : q.U x ∈ Ω) (hJ : 0 ≤ q.J x)
    (speed : ∀ j : Fin 3, |q.U x (v j)| + ConeSpeed.speed (q.U x) ≤ 7/4)
    (i : Fin 2) :
    |current q α (.y i) x| ≤ (7/4 : ℝ) * current q α .t x := by
  have one (z : State) : |matrix q (.y i) x z z| ≤
      (7/4 : ℝ) * (q.J x * A q x z z) := by
    have h := (ConeSpeed.symbol_bound i.succ hu z).trans
      (mul_le_mul_of_nonneg_right (speed i.succ) (ConeSpeed.metric_nonneg hu z))
    simp only [matrix, ColumnFlux.matrix_transverse, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change |q.J x * metric (q.U x) z (symbol i.succ (q.U x) z)| ≤ _
    rw [metric_comm (q.U x) z (symbol i.succ (q.U x) z)]
    rw [abs_mul, abs_of_nonneg hJ]
    calc
      _ ≤ q.J x * ((7/4 : ℝ) * A q x z z) := mul_le_mul_of_nonneg_left h hJ
      _ = _ := by ring
  rw [density]
  unfold current normSq
  calc
    _ ≤ |matrix q (.y i) x (Z q α x) (Z q α x)| +
        ∑ j, |matrix q (.y i) x (B q α j x) (B q α j x)| :=
      (abs_add_le _ _).trans
        (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ (7/4 : ℝ) * (q.J x * A q x (Z q α x) (Z q α x)) +
        ∑ j, (7/4 : ℝ) * (q.J x * A q x (B q α j x) (B q α j x)) :=
      add_le_add (one _) (Finset.sum_le_sum fun j _ => one _)
    _ = _ := by simp [Finset.mul_sum, mul_add]

/-- Positivity of the actual native highest-order current on the tilted slice. -/
theorem pulled_top_density (q : Chart) (α : Word) (x : Point)
    (hu : q.U x ∈ Ω) (hJ : 0 ≤ q.J x)
    (speed : ∀ j : Fin 3, |q.U x (v j)| + ConeSpeed.speed (q.U x) ≤ 7/4)
    (a : Fin 2 → ℝ) (ha : ∑ i, |a i| ≤ 9/16) :
    let E := current q α .t x
    let E' := E - ∑ i, a i * current q α (.y i) x
    E / 64 ≤ E' ∧ E' ≤ (127/64 : ℝ) * E := by
  intro E E'
  have hE : 0 ≤ E := by
    change 0 ≤ current q α .t x
    rw [density]
    exact mul_nonneg hJ (add_nonneg (ConeSpeed.metric_nonneg hu _)
      (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hu _))
  let Q := ∑ i, a i * current q α (.y i) x
  have hQ : |Q| ≤ (63/64 : ℝ)*E := by
    calc
      _ ≤ ∑ i, |a i * current q α (.y i) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i| * ((7/4 : ℝ)*E) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (transverse_current_le q α x hu hJ speed i) (abs_nonneg _)
      _ = (∑ i, |a i|) * ((7/4 : ℝ)*E) := (Finset.sum_mul ..).symm
      _ ≤ (9/16 : ℝ) * ((7/4 : ℝ)*E) := mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num) hE)
      _ = _ := by ring
  change E/64 ≤ E-Q ∧ E-Q ≤ (127/64 : ℝ)*E
  obtain ⟨hlo,hhi⟩ := abs_le.mp hQ
  exact ⟨by linarith only [hhi],by linarith only [hlo]⟩

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.transverse_current_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.pulled_top_density
