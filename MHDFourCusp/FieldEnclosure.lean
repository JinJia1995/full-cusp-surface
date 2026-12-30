import MHDFourCusp.FieldCritical

/-!
# Outward rounding on an integer grid for the critical coefficients
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

/-- Every endpoint is stored in units of 10⁻¹². A reciprocal that is
not separated from zero makes the calculation invalid. -/
def grid : ℤ := 1000000000000

theorem grid_pos : (0:ℝ) < grid := by norm_num [grid]

structure Enclosure (x : ℝ) where
  lo : ℤ
  hi : ℤ
  valid : Bool
  sound : valid = true → (lo : ℝ) ≤ grid*x ∧ grid*x ≤ (hi : ℝ)

variable {x y z : ℝ}

def Enclosure.gives (c : Enclosure x) (a b : ℤ) : Bool :=
  c.valid && decide (a * grid ≤ 1000 * c.lo) && decide (1000 * c.hi ≤ b * grid)

theorem Enclosure.check (c : Enclosure x) {a b : ℤ} (ok : c.gives a b = true) :
    (a : ℝ) ≤ 1000*x ∧ 1000*x ≤ (b : ℝ) := by
  simp only [gives,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨good,h₁⟩,h₂⟩ := ok
  have hl : (a : ℝ)*grid ≤ 1000*c.lo := by exact_mod_cast h₁
  have hh : 1000*(c.hi : ℝ) ≤ b*grid := by exact_mod_cast h₂
  obtain ⟨l,r⟩ := c.sound good
  constructor <;> apply le_of_mul_le_mul_left _ grid_pos <;> linarith only [hl,hh,l,r]

def Enclosure.change (c : Enclosure x) (e : x = y) : Enclosure y :=
  ⟨c.lo,c.hi,c.valid,fun h => e ▸ c.sound h⟩

def enclosedInt (m : ℤ) : Enclosure (m : ℝ) :=
  ⟨grid*m,grid*m,true,by simp⟩

def Enclosure.add (c : Enclosure x) (d : Enclosure y) : Enclosure (x+y) :=
  ⟨c.lo+d.lo,c.hi+d.hi,c.valid && d.valid,by
    intro e
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp e
    rw [Int.cast_add,Int.cast_add,mul_add]
    exact ⟨add_le_add (c.sound p).1 (d.sound q).1,add_le_add (c.sound p).2 (d.sound q).2⟩⟩

def Enclosure.neg (c : Enclosure x) : Enclosure (-x) :=
  ⟨-c.hi,-c.lo,c.valid,by
    intro h
    rw [Int.cast_neg,Int.cast_neg,mul_neg]
    exact ⟨neg_le_neg (c.sound h).2,neg_le_neg (c.sound h).1⟩⟩

def Enclosure.sub (c : Enclosure x) (d : Enclosure y) : Enclosure (x-y) :=
  (c.add d.neg).change (sub_eq_add_neg ..).symm

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.grid_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Enclosure.check
