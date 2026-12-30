import MHDFourCusp.TiltedTopSpeed

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart)
open PressureEnergy (Dir)

theorem pulled_top_relative (q : Chart) (α : Word) (x : Point)
    (hu : q.U x ∈ Ω) (hJ : 0 ≤ q.J x)
    (speed : ∀ j : Fin 3, |q.U x (v j)| + ConeSpeed.speed (q.U x) ≤ 7/4)
    (a : Fin 2 → ℝ) :
    let E := current q α .t x
    let δ := (7/4 : ℝ) * ∑ i, |a i|
    let E' := E - ∑ i, a i * current q α (.y i) x
    (1-δ)*E ≤ E' ∧ E' ≤ (1+δ)*E := by
  intro E δ E'
  let Q := ∑ i, a i * current q α (.y i) x
  have hQ : |Q| ≤ δ*E := by
    calc
      _ ≤ ∑ i, |a i * current q α (.y i) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i| * ((7/4 : ℝ)*E) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (transverse_current_le q α x hu hJ speed i) (abs_nonneg _)
      _ = (∑ i, |a i|) * ((7/4 : ℝ)*E) := (Finset.sum_mul ..).symm
      _ = δ*E := by dsimp [δ]; ring
  change (1-δ)*E ≤ E-Q ∧ E-Q ≤ (1+δ)*E
  obtain ⟨lo,hi⟩ := abs_le.mp hQ
  constructor
  · rw [sub_mul,one_mul]
    exact sub_le_sub_left hi _
  · rw [add_mul,one_mul]
    linarith only [lo]

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.pulled_top_relative
