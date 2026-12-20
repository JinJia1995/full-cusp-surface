import FullCuspCubic

/-!
# Uniform error after rescaling by the square root of the spacing

The following estimates are algebraic. A scale s corresponds to
minimum spacing s squared. Both the normalized displacement and
the normalized spacing retain an error bounded by a constant times s.
-/

namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian Chain
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

namespace Scale

def c₀ (D W L : ℝ) := D*L^4 + W*L^3
def c₁ (D W L K : ℝ) := D*L^3 + 3*W*L^2 + K*L*c₀ D W L
def c₂ (D W L C : ℝ) := D*L^2 + W*L + C*c₀ D W L
def c₃ (D W L K C : ℝ) := C*c₁ D W L K + (D*L + W)

variable {h} {y : Y 2} {z s b ζ D W L j : ℝ}

theorem label (hs : 0 < s) (hD : 0 < D) (hW : 0 < W) (_hL : 0 < L)
    (small : |z| ≤ L*s)
    (curv : |b-beta h y| ≤ W*s)
    (rest : |s^3*ζ - (s^2*z + b*z^3)| ≤ D*|z|^4) :
    |z/s - Z h y ζ| ≤ c₀ D W L * s := by
  let u := z/s
  have scale : s*u = z := mul_div_cancel₀ z hs.ne'
  have hu : |u| ≤ L := by
    rw [show u = z/s from rfl,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact small
  have first : |cubic b u - ζ| ≤ D*L^4*s := by
    apply le_of_mul_le_mul_left _ (pow_pos hs 3)
    calc
      s^3 * |cubic b u - ζ| = |s^3*ζ - (s^2*z + b*z^3)| := by
        conv_lhs => rw [← abs_of_pos (pow_pos hs 3),← abs_mul]
        rw [← abs_neg (s^3*ζ - _)]
        congr 1
        rw [← scale]
        unfold cubic
        ring
      _ ≤ D*|z|^4 := rest
      _ ≤ D*(L*s)^4 := by gcongr
      _ = s^3*(D*L^4*s) := by ring
  have second : |cubic (beta h y) u - cubic b u| ≤ W*L^3*s := by
    rw [show cubic (beta h y) u - cubic b u = (beta h y - b)*u^3 by unfold cubic;ring,
      abs_mul,abs_pow,abs_sub_comm]
    exact (mul_le_mul curv (pow_le_pow_left₀ (abs_nonneg _) hu 3)
      (pow_nonneg (abs_nonneg _) 3) (by positivity)).trans_eq (by ring)
  apply (cubic_distance (beta_positive h y).le u _).trans
  rw [Z_eq]
  exact (abs_sub_le _ (cubic b u) _).trans ((add_le_add second first).trans_eq
    (by unfold c₀;ring))

theorem spacing (hs : 0 < s) (hD : 0 < D) (hW : 0 < W) (hL : 0 < L)
    (small : |z| ≤ L*s) (hz : |ζ| ≤ L)
    (curv : |b-beta h y| ≤ W*s)
    (rest : |j - (s^2 + 3*b*z^2)| ≤ D*|z|^3)
    (label : |z/s - Z h y ζ| ≤ c₀ D W L * s) :
    |j / s^2 - factor h y ζ| ≤ c₁ D W L G.K * s := by
  let u := z/s
  have scale : s*u = z := mul_div_cancel₀ z hs.ne'
  have hu : |u| ≤ L := by
    rw [show u = z/s from rfl,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact small
  let v := Z h y ζ
  have hv : |v| ≤ L := (Z_bound h y ζ).trans hz
  have first : |j/s^2 - (1 + 3*b*u^2)| ≤ D*L^3*s := by
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    calc
      s^2 * |j/s^2 - (1 + 3*b*u^2)| = |j - (s^2 + 3*b*z^2)| := by
        conv_lhs => rw [← abs_of_pos (pow_pos hs 2),← abs_mul]
        congr 1
        rw [← scale]
        field_simp
        ring
      _ ≤ D*|z|^3 := rest
      _ ≤ D*(L*s)^3 := by gcongr
      _ = s^2*(D*L^3*s) := by ring
  have second : |1 + 3*b*u^2 - (1 + 3*beta h y*u^2)| ≤ 3*W*L^2*s := by
    rw [show 1 + 3*b*u^2 - (1 + 3*beta h y*u^2) = 3*(b-beta h y)*u^2 by ring,
      abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 3*(W*s)*L^2 := by gcongr
      _ = _ := by ring
  have third : |1 + 3*beta h y*u^2 - factor h y ζ| ≤ G.K*L*c₀ D W L*s := by
    have piv := beta_positive h y
    have ss : |u+v| ≤ 2*L := (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
    have rem : 0 ≤ c₀ D W L := by unfold c₀;positivity
    rw [show 1 + 3*beta h y*u^2 - factor h y ζ =
        3*beta h y*(u+v)*(u-v) by unfold factor v;ring,abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < 3*beta h y)]
    calc
      _ ≤ 3*beta h y*(2*L)*(c₀ D W L*s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ss (by positivity)) label (abs_nonneg _) (by positivity)
      _ = 6*beta h y*L*c₀ D W L*s := by ring
      _ ≤ G.K*L*c₀ D W L*s := by gcongr;exact (G.beta_bounds h y).2
  exact (abs_sub_le _ (1+3*b*u^2) _).trans
    ((add_le_add first ((abs_sub_le _ (1+3*beta h y*u^2) _).trans
      (add_le_add second third))).trans_eq (by unfold c₁;ring))
omit [NormedSpace ℝ E] in
theorem via (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem solution {U r : E} (hs : 0 < s) (hD : 0 < D) (hW : 0 < W) (hL : 0 < L)
    (small : |z| ≤ L*s)
    (rest : ‖U-z • r‖ ≤ D*|z|^2)
    (vel : ‖r-vector h y‖ ≤ W*s)
    (endpt : ‖vector h y‖ ≤ g.C)
    (label : |z/s - Z h y ζ| ≤ c₀ D W L * s) :
    ‖s⁻¹ • U - Z h y ζ • vector h y‖ ≤ c₂ D W L g.C * s := by
  let u := z/s
  have hu : |u| ≤ L := by
    rw [show u = z/s from rfl,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact small
  have first : ‖s⁻¹ • U - u • r‖ ≤ D*L^2*s := by
    rw [show u = s⁻¹*z by unfold u;ring,mul_smul,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs]
    exact rest.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) small 2) hD.le).trans_eq (by ring))
  have second : ‖u • r - u • vector h y‖ ≤ W*L*s := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hu vel (norm_nonneg _) hL.le).trans_eq (by ring)
  have third : ‖u • vector h y - Z h y ζ • vector h y‖ ≤ g.C*c₀ D W L*s := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul label endpt (norm_nonneg _) (by unfold c₀;positivity)).trans_eq (by ring)
  exact (via _ (u • r) _).trans
    ((add_le_add first ((via _ (u • vector h y) _).trans
      (add_le_add second third))).trans_eq (by unfold c₂;ring))

theorem axial {U r : E} (hs : 0 < s) (hD : 0 < D) (hW : 0 < W) (hL : 0 < L)
    (lower : s^2 ≤ j)
    (rest : ‖j • U - r‖ ≤ D*(L*s))
    (vel : ‖r-vector h y‖ ≤ W*s)
    (bd : ‖j • U‖ ≤ g.C)
    (spacing : |j / s^2 - factor h y ζ| ≤ c₁ D W L G.K * s) :
    ‖s^2 • U - (factor h y ζ)⁻¹ • vector h y‖ ≤ c₃ D W L G.K g.C * s := by
  let V := s^2 • U
  let F := factor h y ζ
  have lo : 1 ≤ F := factor_lower h y ζ
  have fp := one_pos.trans_le lo
  have small : ‖V‖ ≤ g.C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg s).trans lower)] at bd
    rw [show V = s^2 • U from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
    exact (mul_le_mul_of_nonneg_right lower (norm_nonneg _)).trans bd
  have first : ‖F • V - j • U‖ ≤ g.C*c₁ D W L G.K*s := by
    have p : 0 < G.K := G.K_pos h
    have eq : j • U = (j/s^2) • V := by
      unfold V
      rw [← mul_smul,div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    rw [eq,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_mul spacing small (norm_nonneg _) (by unfold c₁ c₀;positivity)).trans_eq
      (by ring)
  have second := (via (j • U) r (vector h y)).trans (add_le_add rest vel)
  have w := (via (F • V) (j • U) (vector h y)).trans (add_le_add first second)
  have sub : 1 ≤ ‖F‖ := by rw [Real.norm_eq_abs,abs_of_pos fp];exact lo
  calc
    _ ≤ ‖F‖ * ‖V - F⁻¹ • vector h y‖ := le_mul_of_one_le_left (norm_nonneg _) sub
    _ = ‖F • V - vector h y‖ := by rw [← norm_smul,smul_sub,smul_inv_smul₀ fp.ne']
    _ ≤ _ := w.trans_eq (by unfold c₃;ring)

end Scale
end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.Scale.axial
