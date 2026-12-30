import MHDFourCusp.FieldEnclosure

/-!
# Products of intervals with either sign
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {x y a b d e : ℝ}

theorem endpoints (h : a ≤ x ∧ x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with h₀|h₀
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 h₀),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 h₀)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 h₀),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 h₀)⟩

theorem corners (h : a ≤ x ∧ x ≤ b) (k : d ≤ y ∧ y ≤ e) :
    min (min (d*a) (e*a)) (min (d*b) (e*b)) ≤ x*y ∧
    x*y ≤ max (max (d*a) (e*a)) (max (d*b) (e*b)) := by
  have da := endpoints k a
  have db := endpoints k b
  rw [mul_comm y a] at da
  rw [mul_comm y b] at db
  exact ⟨(min_le_min da.1 db.1).trans (endpoints h y).1,
    (endpoints h y).2.trans (max_le_max da.2 db.2)⟩

theorem floor_ratio (u v : ℤ) (hv : 0 < v) :
    ((u/v : ℤ) : ℝ)*v ≤ (u : ℝ) := by
  exact_mod_cast Int.ediv_mul_le u hv.ne'

theorem product_range (u v : ℤ)
    (h : (u : ℝ) ≤ (grid*x)*(grid*y) ∧ (grid*x)*(grid*y) ≤ (v : ℝ)) :
    ((u/grid : ℤ) : ℝ) ≤ grid*(x*y) ∧ grid*(x*y) ≤ ((-(-v/grid) : ℤ) : ℝ) := by
  have hg : 0 < grid := by decide
  have f := floor_ratio u grid hg
  have g := floor_ratio (-v) grid hg
  rw [Int.cast_neg] at g
  rw [Int.cast_neg]
  constructor <;> apply le_of_mul_le_mul_right _ grid_pos <;> linarith only [f,g,h.1,h.2]

def Enclosure.mul (c : Enclosure x) (d : Enclosure y) : Enclosure (x*y) :=
  let l := min (min (d.lo*c.lo) (d.hi*c.lo)) (min (d.lo*c.hi) (d.hi*c.hi))
  let r := max (max (d.lo*c.lo) (d.hi*c.lo)) (max (d.lo*c.hi) (d.hi*c.hi))
  ⟨l/grid,-(-r/grid),c.valid && d.valid,by
    intro h
    obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp h
    apply product_range
    simp only [l,r,Int.cast_min,Int.cast_max,Int.cast_mul]
    exact corners (c.sound p) (d.sound q)⟩

def Enclosure.sq (c : Enclosure x) : Enclosure (x^2) :=
  (c.mul c).change (pow_two _).symm

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.endpoints
#print axioms MHDFourCusp.MHD.General.SingleBump.corners
#print axioms MHDFourCusp.MHD.General.SingleBump.floor_ratio
#print axioms MHDFourCusp.MHD.General.SingleBump.product_range
