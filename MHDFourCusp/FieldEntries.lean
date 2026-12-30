import MHDFourCusp.FieldTable

/-!
# The signed rational table for families 7 and 5
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

def Y₁Box (i : Family) : Enclosure (Y₁ b₀ i) :=
  ((projBox i).neg.mul (LBox i)).div (ABox i i i)

def Y₂Box (i : Family) : Enclosure (Y₂ b₀ i) :=
  (othersBox i fun j => ((NBox i j).mul (projBox j)).div (gapBox i j)).neg

def Y₃Box (i : Family) : Enclosure (Y₃ b₀ i) :=
  (othersBox i fun j => othersBox i fun k =>
    (((ABox i j k).mul (projBox j)).mul (projBox k)).div
      ((projBox i).mul (gapBox i k))).neg

def YBox (i : Family) : Enclosure (Y b₀ i) := ((Y₁Box i).add (Y₂Box i)).add (Y₃Box i)

/-- An interval for the entry as printed, with the factor 10³. -/
def Milli (x : ℝ) (l r : ℤ) : Prop := (l : ℝ) ≤ 1000*x ∧ 1000*x ≤ (r : ℝ)

theorem Enclosure.report {x : ℝ} (c : Enclosure x) {a b : ℤ} (h : c.gives a b = true) :
    Milli x a b := c.check h

theorem table_fast :
    Milli (genuine .rightFast (background b₀)) 2371 2372 ∧
    Milli (L b₀ .rightFast) 131 133 ∧
    Milli (Y₁ b₀ .rightFast) (-8) (-7) ∧
    Milli (Y₂ b₀ .rightFast) 552 553 ∧
    Milli (Y₃ b₀ .rightFast) 59 60 ∧
    Milli (Y b₀ .rightFast) 605 606 ∧
    Milli (Z b₀ .rightFast .leftFast .leftSlow) 36 37 ∧
    Milli (Z b₀ .rightFast .leftFast .rightSlow) 424 426 ∧
    Milli (Z b₀ .rightFast .leftSlow .rightSlow) 157 158 := by
  rw [genuine_A critical_mem]
  refine ⟨(ABox _ _ _).report ?_,(LBox _).report checks_L.1,
    (Y₁Box _).report ?_,(Y₂Box _).report ?_,(Y₃Box _).report ?_,(YBox _).report ?_,
    (ZBox _ _ _).report ?_,(ZBox _ _ _).report ?_,(ZBox _ _ _).report ?_⟩ <;> decide +kernel

theorem table_slow :
    Milli (genuine .rightSlow (background b₀)) 866 867 ∧
    Milli (L b₀ .rightSlow) (-706) (-705) ∧
    Milli (Y₁ b₀ .rightSlow) 298 299 ∧
    Milli (Y₂ b₀ .rightSlow) 1239 1240 ∧
    Milli (Y₃ b₀ .rightSlow) 659 660 ∧
    Milli (Y b₀ .rightSlow) 2196 2198 ∧
    Milli (Z b₀ .rightSlow .leftFast .leftSlow) 11 12 ∧
    Milli (Z b₀ .rightSlow .leftFast .rightFast) (-181) (-180) ∧
    Milli (Z b₀ .rightSlow .leftSlow .rightFast) (-129) (-128) := by
  rw [genuine_A critical_mem]
  refine ⟨(ABox _ _ _).report ?_,(LBox _).report checks_L.2,
    (Y₁Box _).report ?_,(Y₂Box _).report ?_,(Y₃Box _).report ?_,(YBox _).report ?_,
    (ZBox _ _ _).report ?_,(ZBox _ _ _).report ?_,(ZBox _ _ _).report ?_⟩ <;> decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Enclosure.report
#print axioms MHDFourCusp.MHD.General.SingleBump.table_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.table_slow
