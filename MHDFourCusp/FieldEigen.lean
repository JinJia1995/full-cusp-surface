import MHDFourCusp.FieldDirections

/-!
# Differentiation of the physical left eigenvector equation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open PlaneEquations (speedDerivative)
variable {b : ℝ}

def A (b : ℝ) (i j k : Family) := row b i (firstAction b j k)
def E (b : ℝ) (i j k : Family) := dRow b i j (col b k)
def Δ (b : ℝ) (i k : Family) := c b i - c b k

theorem residual_zero (hb : b ∈ fields) (i j k : Family) :
    (fun t => (magnetosonicRow i ∘ line b j) t
      (longitudinal (line b j t) (col b k) -
        (eigenvalue i ∘ line b j) t • col b k)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
  filter_upwards [variation_oblique j (background_oblique hb)] with t ht
  simp only [Function.comp_apply,map_sub,magnetosonicRow_eigen i ht,map_smul,
    smul_eq_mul,sub_self]

theorem row_identity (hb : b ∈ fields) (i j k : Family) :
    (c b k-c b i)*E b i j k + A b i j k =
      dSpeed b i j * (if i = k then 1 else 0) := by
  have g := (action_twice hb j k).sub ((speed_twice hb i j).scale (col b k))
  have h := ((row_twice hb i j).apply g).zero (residual_zero hb i j k)
  have e := h.1
  simp only [Function.comp_apply,line,variation_zero,col,column_eigen k (background_oblique hb),
    map_sub,map_smul,smul_eq_mul,magnetosonicRow_pair i k (background_oblique hb)] at e
  unfold E A row col c
  linarith only [e]

theorem speed_A (hb : b ∈ fields) (i j : Family) : dSpeed b i j = A b i j i := by
  simpa using (row_identity hb i j i).symm

theorem genuine_A (hb : b ∈ fields) (i : Family) : genuine i (background b) = A b i i i :=
  speed_A hb i i

theorem distinct_gap (hb : b ∈ fields) {i k : Family} (h : i ≠ k) : Δ b i k ≠ 0 :=
  sub_ne_zero.mpr ((eigenvalue_injective (background_oblique hb)).ne h)

theorem row_other (hb : b ∈ fields) (i j k : Family) (h : i ≠ k) :
    E b i j k = A b i j k / Δ b i k := by
  have e := row_identity hb i j k
  rw [if_neg h] at e
  rw [eq_div_iff (distinct_gap hb h),Δ]
  linarith only [e]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.residual_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.row_identity
#print axioms MHDFourCusp.MHD.General.SingleBump.speed_A
#print axioms MHDFourCusp.MHD.General.SingleBump.genuine_A
#print axioms MHDFourCusp.MHD.General.SingleBump.distinct_gap
#print axioms MHDFourCusp.MHD.General.SingleBump.row_other
