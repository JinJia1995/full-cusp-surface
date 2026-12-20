import EulerSymbols

/-!
# Isentropic Euler in symmetric variables

Write U = (q,v) and let κq be the sound speed. To read the matrix
equation in components, take the material derivative of each entry.
The remaining term is κq times the divergence of v in the first row
and κq times the gradient of q in the velocity rows. The branch sign
enters only in the choice of the acoustic wave.
-/
namespace Cusp.Euler
open Cartesian

variable {n : ℕ}

/-- The scalar equation and the velocity equations, with direction zero
written separately from the transverse directions. -/
def Equations (κ : ℝ) (U : Space n → State n) (x : Space n) : Prop :=
  let D := fun i : Index n => fderiv ℝ U x (e i)
  let material := fun j : Index n => D none j + U x (some 0) * D (some 0) j +
    ∑ i : Fin n, U x (some i.succ) * D (some i.succ) j
  let divV := D (some 0) (some 0) + ∑ i : Fin n, D (some i.succ) (some i.succ)
  material none + κ * U x none * divV = 0 ∧
    ∀ j : Fin (n+1), material (some j) + κ * U x none * D (some j) none = 0

theorem equations (κ s : ℝ) (U : Space n → State n) (x : Space n) :
    Reg.PhysicalEquation e none (some 0) (fun i : Fin n => some i.succ)
      (symbols n κ s) (C κ 0) U x ↔ Equations κ U x := by
  let D := fun i : Index n => fderiv ℝ U x (e i)
  let R := D none + ∑ i : Fin (n+1), C κ i (U x) (D (some i))
  have matrix_eq : Reg.PhysicalEquation e none (some 0) (fun i : Fin n => some i.succ)
      (symbols n κ s) (C κ 0) U x ↔ R = 0 := by
    unfold R
    rw [Fin.sum_univ_succ,← add_assoc]
    rfl
  have row (j : Index n) : R j = D none j +
      ∑ i : Fin (n+1), C κ i (U x) (D (some i)) j := by
    change proj j R = _
    unfold R
    rw [map_add,map_sum]
    rfl
  have scalar : R none = D none none + U x (some 0) * D (some 0) none +
      (∑ i : Fin n, U x (some i.succ) * D (some i.succ) none) +
      κ * U x none * (D (some 0) (some 0) + ∑ i : Fin n, D (some i.succ) (some i.succ)) := by
    rw [row]
    simp [C_apply,PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,
      Fin.sum_univ_succ]
    ring
  have velocity (j : Fin (n+1)) : R (some j) = D none (some j) +
      U x (some 0) * D (some 0) (some j) +
      (∑ i : Fin n, U x (some i.succ) * D (some i.succ) (some j)) +
      κ * U x none * D (some j) none := by
    rw [row]
    simp [C_apply,PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,
      mul_ite]
    rw [Fin.sum_univ_succ]
    ring
  rw [matrix_eq]
  constructor
  · intro h
    exact ⟨scalar.symm.trans (congrArg (proj none) h),
      fun j => (velocity j).symm.trans (congrArg (proj (some j)) h)⟩
  · intro h
    apply PiLp.ext
    intro i
    cases i with
    | none => exact scalar.trans h.1
    | some j => exact (velocity j).trans (h.2 j)

end Cusp.Euler
