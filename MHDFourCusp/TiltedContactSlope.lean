import MHDFourCusp.TiltedContactBump
import MHDFourCusp.PlaneFlow

/-!
# Uniform slope of the four contact lifts

The moving center costs one spatial derivative. We estimate the actual
height times the inverse physical support radius, which is of order
ε^44. No inverse power of the collapsing spacing is used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.Cauchy.CuspRoof
open Cusp Cartesian FullAtlas Set Filter Topology

variable {h w L C b : ℝ} {S X : Y 2 → ℝ}

theorem price_of_deriv (smoothX : ContDiff ℝ 10 X)
    (price : ∀ y, ‖fderiv ℝ X y‖ ≤ C) (y z : Y 2) : |X y-X z| ≤ C*‖y-z‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Y 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => smoothX.differentiable (by norm_num) x)
    (fun x _ => price x) (mem_univ y) (mem_univ z)

theorem section_dist (p q : Space 2) :
    |longitudinal 2 p-longitudinal 2 q| ≤ dist p q ∧
      ‖transverse p-transverse q‖ ≤ dist p q := by
  constructor
  · rw [← Real.dist_eq]
    exact dist_le_pi_dist p q (some 0)
  · rw [← dist_eq_norm]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist p q (some j.succ)

private theorem argument {x x' X X' D : ℝ} (hw : 0 < w)
    (hx : |x-x'| ≤ D) (hy : |X-X'| ≤ C*D) :
    |(x-X)/w-(x'-X')/w| ≤ ((1+C)/w)*D := by
  rw [← sub_div,abs_div,abs_of_pos hw,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hw.le
  rw [show x-X-(x'-X') = (x-x')-(X-X') by ring,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem lift_price (hh : 0 < h) (hw : 0 < w) (hL : 0 ≤ L)
    (lip : ∀ a b, |peak a-peak b| ≤ L*|a-b|)
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (bounds : ∀ y, 0 < S y ∧ S y ≤ 2*h)
    (lipS : ∀ y z, |S y-S z| ≤ b*‖y-z‖)
    (lipX : ∀ y z, |X y-X z| ≤ C*‖y-z‖)
    (p q : Space 2) :
    top (lift h w S X) p - top (lift h w S X) q ≤
      (b+3*h*(L*((1+C)/w)))*dist p q := by
  let y := transverse p
  let z := transverse q
  let u := (longitudinal 2 p-X y)/w
  let v := (longitudinal 2 q-X z)/w
  obtain ⟨hx,hy⟩ := section_dist p q
  have harg : |u-v| ≤ ((1+C)/w)*dist p q :=
    argument hw hx ((lipX y z).trans (mul_le_mul_of_nonneg_left hy hC))
  have hpeak : peak u-peak v ≤ L*((1+C)/w)*dist p q := by
    rw [mul_assoc]
    exact (le_abs_self _).trans ((lip u v).trans (mul_le_mul_of_nonneg_left harg hL))
  have first : (S y-S z)*peak u ≤ b*dist p q := by
    have hs := (le_abs_self _).trans ((lipS y z).trans (mul_le_mul_of_nonneg_left hy hb))
    exact (mul_le_mul_of_nonneg_right hs (peak_bounds u).1).trans
      (mul_le_of_le_one_right (mul_nonneg hb dist_nonneg) (peak_bounds _).2)
  have second : (h+S z)*(peak u-peak v) ≤ 3*h*(L*((1+C)/w)*dist p q) := by
    have hs : h+S z ≤ 3*h := by linarith only [(bounds z).2]
    exact (mul_le_mul_of_nonneg_left hpeak (add_pos hh (bounds z).1).le).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))
  change (h+S y)*peak u-(h+S z)*peak v ≤ _
  rw [show (h+S y)*peak u-(h+S z)*peak v =
    (S y-S z)*peak u+(h+S z)*(peak u-peak v) by ring, add_mul b, mul_assoc (3*h)]
  exact add_le_add first second

theorem price_small (P L C : ℝ) {W : ℝ} (hw : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 8*P*ε^51+3*ε^50*(L*((1+C)/(W*ε^6))) ≤ 1/64 := by
  have temp : ∀ᶠ ε : ℝ in 𝓝 0, 8*P*ε^51+3*ε^44*(L*((1+C)/W)) < 1/64 :=
    (show ContinuousAt (fun ε : ℝ => 8*P*ε^51+3*ε^44*(L*((1+C)/W))) 0
      by fun_prop).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [temp.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε he hp
  have hε : 0 < ε := hp
  refine le_trans (le_of_eq ?_) he.le
  field_simp
  ring

end MHDFourCusp.Cauchy.CuspRoof
end
#print axioms MHDFourCusp.Cauchy.CuspRoof.lift_price
#print axioms MHDFourCusp.Cauchy.CuspRoof.price_small
