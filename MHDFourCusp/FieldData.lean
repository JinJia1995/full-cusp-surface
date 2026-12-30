import MHDFourCusp.FieldSeed
import MHDFourCusp.FieldReciprocal
import MHDFourCusp.FieldCoefficients

/-!
# Integer enclosures of the speeds, projection and matrix derivatives
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

def oneBox : Enclosure 1 := (enclosedInt 1).change (by norm_num)
def twoBox : Enclosure 2 := (enclosedInt 2).change (by norm_num)
def gammaBox : Enclosure gamma :=
  ((enclosedInt 5).div (enclosedInt 3)).change (by norm_num [gamma])

def dBox : Enclosure (b₀^2) :=
  ⟨1049633478923,1049633478924,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [narrow_critical.1,narrow_critical.2]⟩

def fastBox : Enclosure (fast b₀) :=
  ⟨1629161522137,1629161522139,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [narrow_fast.1,narrow_fast.2]⟩

def slowBox : Enclosure (slow b₀) :=
  ⟨628861044832,628861044834,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [narrow_slow.1,narrow_slow.2]⟩

def cBox : (i : Family) → Enclosure (c b₀ i)
  | .leftFast => fastBox.neg.change (by
      rw [fast_c critical_mem rfl,show Family.leftFast.sign = -1 by rfl,neg_one_mul])
  | .leftSlow => slowBox.neg.change (by
      rw [slow_c critical_mem rfl,show Family.leftSlow.sign = -1 by rfl,neg_one_mul])
  | .rightSlow => slowBox.change (by
      rw [slow_c critical_mem rfl,show Family.rightSlow.sign = 1 by rfl,one_mul])
  | .rightFast => fastBox.change (by
      rw [fast_c critical_mem rfl,show Family.rightFast.sign = 1 by rfl,one_mul])

def wBox (i : Family) : Enclosure (w b₀ i) := (cBox i).sq.sub oneBox

def projBox (i : Family) : Enclosure (proj b₀ i) :=
  oneBox.div (twoBox.mul (oneBox.add (wBox i).sq))

def gapBox (i j : Family) : Enclosure (Δ b₀ i j) := (cBox i).sub (cBox j)

def deltaBox (i j : Family) : Enclosure (if i = j then 1 else 0) :=
  if h : i = j then oneBox.change (by rw [if_pos h])
  else (enclosedInt 0).change (by simp [h])

theorem projection_range :
    (projBox .rightFast).gives 133 134 = true ∧ (projBox .rightSlow).gives 366 367 = true := by
  decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.projection_range
