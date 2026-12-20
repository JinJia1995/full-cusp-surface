import PeriodicIntegral

/-!
# Independence of the transverse period cell

For a finite set of transverse indices, normalize just the intervals
in this set to start at zero. Inserting one index changes only the
two endpoints of that coordinate, whose distance is one period.
The longitudinal endpoints are unchanged at every step.
-/
namespace Cusp.Cartesian
open Set Strip MeasureTheory

variable {n : ℕ}

theorem transverse_integral {period : Fin n → ℝ} (hp : ∀ j, 0 < period j)
    (a b : Point n) (width : ∀ j : Fin n, b j.succ - a j.succ = period j)
    (g : Point n → ℝ) (hg : LocallyIntegrable g volume)
    (per : ∀ j, ∀ᵐ x ∂volume, g (x + period j • (Pi.single j.succ 1 : Point n)) = g x) :
    (∫ x in Icc a b, g x) =
      ∫ x in Icc (Fin.cases (a 0) (fun _ => 0) : Point n) (Fin.cases (b 0) period), g x := by
  let face (x : Point n) (p : Fin n → ℝ) (S : Finset (Fin n)) : Point n :=
    Fin.cases (x 0) (fun j => if j ∈ S then p j else x j.succ)
  have empty (x p) : face x p ∅ = x := by
    funext i
    cases i using Fin.cases <;> simp [face]
  have all (x p) : face x p Finset.univ = Fin.cases (x 0) p := by
    funext i
    cases i using Fin.cases <;> simp [face]
  have next (x p) (S : Finset (Fin n)) (j : Fin n) :
      face x p (insert j S) = Function.update (face x p S) j.succ (p j) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.update_of_ne j.succ_ne_zero.symm]; rfl
    | succ i =>
      by_cases h : i = j
      · subst i
        simp [face]
      · rw [Function.update_of_ne (mt Fin.succ_inj.mp h)]
        simp [face,h]
  have normalized (S : Finset (Fin n)) : (∫ x in Icc a b, g x) =
      ∫ x in Icc (face a 0 S) (face b period S), g x := by
    induction S using Finset.induction_on with
    | empty => rw [empty,empty]
    | @insert j S hj ih =>
      rw [next,next]
      have size : face b period S j.succ - face a 0 S j.succ = period j := by
        simpa [face,hj] using width j
      have move := periodic_integral (face a 0 S) (face b period S) j.succ 0
        (by rw [size]; exact hp j) g hg (by rw [size]; exact per j)
      rw [size,zero_add] at move
      exact ih.trans move
  simpa only [all] using normalized Finset.univ

end Cusp.Cartesian
