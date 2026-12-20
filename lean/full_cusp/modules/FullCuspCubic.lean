import FullCuspTube

/-!
# The inverse of the cubic profile

The scaled label is the inverse of a cubic with derivative at
least one. In particular this inverse does not amplify the error
in the scaled displacement.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian Chain
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

def mass (y : Y 2) (t : ℝ) := pos h 1 t y (G.A h y t)
def centerState (y : Y 2) (t : ℝ) := state h 0 t y (G.A h y t)
def beta (y : Y 2) := pos h 3 (T h y) y ((chart h).center y) / 6
def vector (y : Y 2) := state h 1 (T h y) y ((chart h).center y)

def cubic (B u : ℝ) := u + B*u^3

theorem cubic_distance {B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    |u-v| ≤ |cubic B u - cubic B v| := by
  have hc : 0 ≤ B*(u^2+u*v+v^2) :=
    mul_nonneg hB (by nlinarith [sq_nonneg (u+v),sq_nonneg u,sq_nonneg v])
  have eq : cubic B u - cubic B v = (u-v)*(1+B*(u^2+u*v+v^2)) := by unfold cubic;ring
  rw [eq,abs_mul,abs_of_nonneg (by linarith only [hc] : 0 ≤ 1+B*(u^2+u*v+v^2))]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hc])

theorem cubic_root {B : ℝ} (hB : 0 ≤ B) (ζ : ℝ) :
    ∃ u ∈ Icc (-|ζ|) |ζ|, cubic B u = ζ := by
  apply intermediate_value_Icc (neg_le_self (abs_nonneg ζ))
  · unfold cubic
    fun_prop
  · have plus : 0 ≤ B*|ζ|^3 := by positivity
    unfold cubic
    rw [show (-|ζ|)^3 = -|ζ|^3 by ring]
    constructor <;> linarith only [plus,neg_abs_le ζ,le_abs_self ζ]

theorem beta_bounds (y : Y 2) : 0 < beta h y ∧ 6*beta h y ≤ G.K := by
  have t := final_mem h y
  have a := G.closed_label t
  have q := G.bend (pick h y) y _ (early h y _ t) _ a
  rw [beta,← G.end_label,G.spacing_formula t a]
  constructor <;> linarith only [G.convex,q.1,q.2]

theorem beta_positive (h : g.Covered) (y : Y 2) : 0 < beta h y :=
  div_pos ((chart h).curvature y _ ((chart h).inside y)) (by norm_num)

def Z (y : Y 2) (ζ : ℝ) := (cubic_root (beta_positive h y).le ζ).choose

theorem Z_eq (y : Y 2) (ζ : ℝ) : cubic (beta h y) (Z h y ζ) = ζ :=
  (cubic_root (beta_positive h y).le ζ).choose_spec.2

theorem Z_bound (y : Y 2) (ζ : ℝ) : |Z h y ζ| ≤ |ζ| :=
  abs_le.mpr (cubic_root (beta_positive h y).le ζ).choose_spec.1

theorem Z_unique (y : Y 2) (ζ u : ℝ) (eq : cubic (beta h y) u = ζ) : u = Z h y ζ := by
  have b := cubic_distance (beta_positive h y).le u (Z h y ζ)
  rw [eq,Z_eq,sub_self,abs_zero] at b
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm b (abs_nonneg _)))

def factor (y : Y 2) (ζ : ℝ) := 1 + 3*beta h y*(Z h y ζ)^2

theorem factor_lower (y : Y 2) (ζ : ℝ) : 1 ≤ factor h y ζ :=
  le_add_of_nonneg_right (mul_nonneg (by linarith only [beta_positive h y]) (sq_nonneg _))

def shifted (y : Y 2) (t ζ : ℝ) :=
  G.X h y t + Real.sqrt (G.mass h y t)^3 * ζ

structure ScaledAt (C : ℝ) (y : Y 2) (t ζ a : ℝ) : Prop where
  label : a ∈ Icc (-G.r) G.r
  position : pos h 0 t y a = G.shifted h y t ζ
  positive : 0 < G.mass h y t
  near_label : |(a-G.A h y t)/Real.sqrt (G.mass h y t) - Z h y ζ| ≤
    C * Real.sqrt (G.mass h y t)
  spacing : |pos h 1 t y a / G.mass h y t - factor h y ζ| ≤ C * Real.sqrt (G.mass h y t)
  solution : ‖(Real.sqrt (G.mass h y t))⁻¹ •
    (field h (event t (G.shifted h y t ζ) y) - G.centerState h y t) -
      Z h y ζ • vector h y‖ ≤ C * Real.sqrt (G.mass h y t)
  axial : ‖G.mass h y t • dx h y t (G.shifted h y t ζ) -
    (factor h y ζ)⁻¹ • vector h y‖ ≤ C * Real.sqrt (G.mass h y t)

def Profile : Prop := ∀ L : ℝ, 0 < L → ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
    ∀ y, ∀ t ∈ Ico (T h y-α) (T h y), ∀ ζ : ℝ, |ζ| ≤ L →
      ∃ a, G.ScaledAt h C y t ζ a

end
end Cusp.FullAtlas.Cuts.Geometry
