import MHDFourCusp.GeneralBackground

/-!
# The unique critical field for pressure data
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

/-- The variable in the cubic is the square of the longitudinal field. -/
def polynomial (d : ℝ) := 64*d^3 - 64*d^2 + 272*d - 289

theorem polynomial_gap {x y : ℝ} (h : x ≤ y) :
    250*(y-x) ≤ polynomial y-polynomial x := by
  unfold polynomial
  have e := mul_nonneg (sub_nonneg.mpr h)
    (show (0:ℝ) ≤ 16*(y-x)^2+48*(y+x-2/3)^2+2/3 by positivity)
  linarith only [e]

theorem polynomial_strict : StrictMono polynomial := by
  intro x y h
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr h))
    (polynomial_gap h.le))

theorem polynomial_root :
    ∃ d ∈ Ioo (104963/100000 : ℝ) (104964/100000), polynomial d = 0 := by
  have hl : polynomial (104963/100000) < 0 := by norm_num [polynomial]
  have hr : 0 < polynomial (104964/100000) := by norm_num [polynomial]
  have hc : Continuous polynomial := by unfold polynomial; fun_prop
  obtain ⟨d,_,h⟩ := intermediate_value_Icc (by norm_num :
      (104963/100000 : ℝ) ≤ 104964/100000) hc.continuousOn (show (0:ℝ) ∈ _ from ⟨hl.le,hr.le⟩)
  refine ⟨d,⟨polynomial_strict.lt_iff_lt.mp ?_,polynomial_strict.lt_iff_lt.mp ?_⟩,h⟩ <;>
    rwa [h]

def d₀ := polynomial_root.choose

def b₀ := Real.sqrt d₀

theorem root_bounds : 104963/100000 < d₀ ∧ d₀ < 104964/100000 :=
  polynomial_root.choose_spec.1

theorem root_zero : polynomial d₀ = 0 := polynomial_root.choose_spec.2

theorem root_iff (d : ℝ) : polynomial d = 0 ↔ d = d₀ := by
  rw [← root_zero, polynomial_strict.injective.eq_iff]

theorem critical_sq : b₀^2 = d₀ :=
  Real.sq_sqrt (by linarith only [root_bounds.1])

theorem critical_bounds : 102451/100000 < b₀ ∧ b₀ < 102453/100000 := by
  rw [b₀, Real.lt_sqrt (by norm_num),Real.sqrt_lt (by linarith only [root_bounds.1]) (by norm_num)]
  constructor <;> linarith only [root_bounds.1,root_bounds.2]

theorem critical_mem : b₀ ∈ fields := by
  rw [mem_fields,critical_sq]
  exact ⟨by linarith only [critical_bounds.1],by linarith only [root_bounds.1],
    by linarith only [root_bounds.2]⟩

theorem field_gap {x y : ℝ} (hx : x ∈ fields) (hy : y ∈ fields) (h : x ≤ y) :
    500*(y-x) ≤ polynomial (y^2)-polynomial (x^2) := by
  have e : 0 ≤ (y-x)*(y+x-2) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith only [hx.1,hy.1])
  exact le_trans (by linarith only [e]) (polynomial_gap
    (pow_le_pow_left₀ (mem_fields.mp hx).1.le h 2))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.polynomial_gap
#print axioms MHDFourCusp.MHD.General.SingleBump.polynomial_strict
#print axioms MHDFourCusp.MHD.General.SingleBump.polynomial_root
#print axioms MHDFourCusp.MHD.General.SingleBump.root_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.root_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.root_iff
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_sq
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_mem
#print axioms MHDFourCusp.MHD.General.SingleBump.field_gap
