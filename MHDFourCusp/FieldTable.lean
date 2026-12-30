import MHDFourCusp.FieldData

/-!
# Bounds for the entries of the interaction tensor
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

def ABox (i j k : Family) : Enclosure (A b₀ i j k) :=
  let u := (gammaBox.mul (cBox k)).add
    ((cBox i).mul (oneBox.neg.add (((wBox j).sub oneBox).mul (wBox k))))
  let v := ((dBox.mul (wBox i)).mul (wBox k)).div (cBox i)
  let h := ((wBox i).mul (wBox j)).mul (cBox k)
  (((cBox j).mul (deltaBox i k)).add
    ((projBox i).mul ((u.sub v).add h))).change (A_eq critical_mem i j k).symm

def NBox (i j : Family) : Enclosure (N b₀ i j) :=
  (twoBox.mul (ABox i i j)).add (ABox i j i)

def quadraticBox (i : Family) : Enclosure (quadratic b₀ i) :=
  let u := oneBox.add gammaBox
  let v := (cBox i).mul (u.add ((u.sub (twoBox.mul (wBox i))).mul (wBox i)))
  let h := ((dBox.mul u).mul (wBox i).sq).div (cBox i)
  ((projBox i).mul (v.add h)).change (quadratic_eq critical_mem i).symm

def ZBox (i j k : Family) : Enclosure (Z b₀ i j k) :=
  let d := ((projBox j).mul (projBox k)).div (projBox i)
  let e := ((ABox i j k).div (gapBox i k)).sub ((ABox i k j).div (gapBox i j))
  (d.mul (gapBox k j)).mul e

def others : Family → Fin 3 → Family
  | .leftFast => ![.leftSlow,.rightSlow,.rightFast]
  | .leftSlow => ![.leftFast,.rightSlow,.rightFast]
  | .rightSlow => ![.leftFast,.leftSlow,.rightFast]
  | .rightFast => ![.leftFast,.leftSlow,.rightSlow]

theorem sum_others (f : Family → ℝ) (i : Family) :
    ∑ j ∈ Finset.univ.erase i, f j =
      f (others i 0) + (f (others i 1) + f (others i 2)) := by
  have e : Finset.univ.erase i = {others i 0,others i 1,others i 2} := by
    cases i <;> decide
  rw [e]
  cases i <;> simp [others]

def othersBox (i : Family) {f : Family → ℝ} (g : ∀ j, Enclosure (f j)) :
    Enclosure (∑ j ∈ Finset.univ.erase i, f j) :=
  ((g (others i 0)).add
    ((g (others i 1)).add (g (others i 2)))).change (sum_others f i).symm

def LBox (i : Family) : Enclosure (L b₀ i) :=
  (quadraticBox i).add (othersBox i fun j => ((NBox i j).mul (ABox j i i)).div (gapBox i j))

theorem checks_L :
    (LBox .rightFast).gives 131 133 = true ∧ (LBox .rightSlow).gives (-706) (-705) = true := by
  decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.sum_others
#print axioms MHDFourCusp.MHD.General.SingleBump.checks_L
