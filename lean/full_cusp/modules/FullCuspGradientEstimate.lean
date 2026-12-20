import FullCuspGradientBase

/-! The full incoming differential in the cubic scaling.

The axial column already has an error of order √m. Apply the exact
graph chain rule before estimating. The regular term comes with a
factor m, while the change of the conormal costs one time and one
label displacement.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian Chain FullMixed FullGraph
open scoped Topology ContDiff
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : Geometry g) {h : g.Covered} {y : Y 2}
  {a ζ t B C D L m s p p₀ x : ℝ}

def scaleWidth (L : ℝ) := L + (g.C/G.k + 1)/G.a

theorem near_contact (ht : t ∈ inside h y) (small : G.mass h y t ≤ 1)
    (hz : |ζ| ≤ L) (ha : a ∈ Icc (-G.r) G.r) (eq : pos h 0 t y a = G.shifted h y t ζ) :
    dist a ((chart h).center y) + dist t (T h y) ≤ G.scaleWidth L * Real.sqrt (G.mass h y t) := by
  have tc := Ioo_subset_Icc_self ht
  have move := G.A_lip tc (final_mem h y)
  have shift := G.short_label ht ha hz eq
  have mass := G.mass_pos ht
  have low := (G.mass_rate tc).1
  have c : G.mass h y t ≤ Real.sqrt (G.mass h y t) := by
    nlinarith only [Real.sq_sqrt mass.le,Real.sqrt_nonneg (G.mass h y t),small]
  have change : (g.C/G.k + 1)*|t-T h y| ≤ (g.C/G.k + 1)/G.a * Real.sqrt (G.mass h y t) := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht.2),div_mul_eq_mul_div,
      le_div_iff₀ G.slow,mul_assoc,mul_comm (T h y-t)]
    exact mul_le_mul_of_nonneg_left (low.trans c)
      (add_nonneg (div_nonneg g.bound.le G.convex.le) zero_le_one)
  rw [← G.end_label h y,Real.dist_eq,Real.dist_eq,scaleWidth,add_mul]
  linarith only [move,shift,change,abs_sub_le a (G.A h y t) (G.A h y (T h y))]

private theorem rescale_column {u ux q r : E}
    (chain : u + (p-x) • ux = q)
    (axial : ‖m • ux - r‖ ≤ C*s)
    (hm : 0 < m) (hms : m ≤ s) (hx : |x| ≤ 1)
    (hp : |p| ≤ B) (hq : ‖q‖ ≤ B)
    (near : |p-p₀| ≤ D*s) (hr : ‖r‖ ≤ L) :
    ‖m • u - (x-p₀) • r‖ ≤ (B + (1+B)*C + D*L)*s := by
  have eq : m • u - (x-p₀) • r =
      m • q + (x-p) • (m • ux - r) + (p₀-p) • r := by
    rw [← chain]
    module
  have first : ‖m • q‖ ≤ B*s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm]
    exact mul_le_mul hq hms hm.le ((norm_nonneg _).trans hq)
  have second : ‖(x-p) • (m • ux - r)‖ ≤ (1+B)*C*s := by
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add hx hp)) axial
      (norm_nonneg _) (add_nonneg zero_le_one ((abs_nonneg _).trans hp))
  have third : ‖(p₀-p) • r‖ ≤ D*L*s := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm,mul_right_comm]
    exact mul_le_mul near hr (norm_nonneg _) ((abs_nonneg _).trans near)
  rw [eq,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add first second)) third)

def gradientError (B C L : ℝ) := 3*B + (1+3*B)*C + (3*B*G.scaleWidth L)*g.C

set_option maxHeartbeats 650000 in
theorem gradient_column {P : ι → Coord → Triple E} (jets : Pieces g P B) (hB : 0 < B)
    (lift : (chart h).LiftAlong y (posPart (P (pick h y))) (statePart (P (pick h y))))
    (ht : t ∈ inside h y) (small : G.mass h y t ≤ 1) (hz : |ζ| ≤ L)
    (scale : G.ScaledAt h C y t ζ a) (d : Space 2) (hd : ‖d‖ ≤ 1) :
    let X := posPart (P (pick h y))
    let R := fderiv ℝ X (T h y,y,(chart h).center y)
    ‖G.mass h y t • fderiv ℝ (field h) (event t (G.shifted h y t ζ) y) d -
      (factor h y ζ)⁻¹ • (Chart.conormal (Chart.velocity R) (Chart.slopes R) d • vector h y)‖ ≤
      G.gradientError B C L * Real.sqrt (G.mass h y t) := by
  intro X R
  let i := pick h y
  let Q := statePart (P i)
  let z : Coord := (t,y,a)
  have timeOK := early h y t (Ioo_subset_Icc_self ht)
  have labelOK := G.restrict scale.label
  have reg := jets.regular i y t timeOK a labelOK
  have now : X z = G.shifted h y t ζ :=
    (lift.value t ht a labelOK).trans scale.position
  have phys : DifferentiableAt ℝ (field h) (event t (X z) y) := by
    rw [show X z = (chart h).P 0 t y a from lift.value t ht a labelOK]
    exact (chart h).regular y t ht a labelOK
  have chain := Chart.graph_chain (X := X) (Q := Q) (x := z)
    (reg.fst.differentiableAt (by norm_num)) (reg.snd.fst.differentiableAt (by norm_num))
    phys (lift.actual t ht a labelOK) d
  rw [now] at chain
  have first := jets.first_bound i y timeOK labelOK d hd
  have close := jets.first_lip i y timeOK (early h y _ (final_mem h y))
    labelOK ((chart h).inside y) d hd
  have near := close.trans (mul_le_mul_of_nonneg_left
    (G.near_contact ht small hz scale.label scale.position) (by positivity))
  rw [← mul_assoc] at near
  have hm : G.mass h y t ≤ Real.sqrt (G.mass h y t) := by
    nlinarith only [Real.sq_sqrt scale.positive.le,Real.sqrt_nonneg (G.mass h y t),small]
  have hfactor := factor_lower h y ζ
  have hr : ‖(factor h y ζ)⁻¹ • vector h y‖ ≤ g.C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hfactor))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hfactor)).trans
      (vector_bound h y)
  have hx : |d (some 0)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm d _).trans hd
  rw [Chart.conormal_eq,smul_comm (factor h y ζ)⁻¹]
  exact rescale_column chain scale.axial scale.positive hm hx first.1 first.2 near hr

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.gradient_column
