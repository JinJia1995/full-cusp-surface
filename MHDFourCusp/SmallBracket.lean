import MHDFourCusp.SmallChange

/-!
# Small coefficients of the corrected pressure column

The normal derivative of the spacing enters the bracket multiplied by
the shift and the polarization. These two factors supply the required
powers of ε. In the change of the column the factor ε⁻¹ on the tilt
is paired with V or its derivative. Both have size ε².
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallBracket
open Cusp Top
open PressureRows (Chart)
open PressureEnergy (Col Dir)

theorem act {M : State →L[ℝ] State} {v : State} {r s : ℝ}
    (hM : ‖M‖ ≤ r) (hv : ‖v‖ ≤ s) : ‖M v‖ ≤ r * s :=
  (M.le_of_opNorm_le hM v).trans
    (mul_le_mul_of_nonneg_left hv ((norm_nonneg M).trans hM))

theorem scale {b : ℝ} {v : State} {r s : ℝ}
    (hb : |b| ≤ r) (hv : ‖v‖ ≤ s) : ‖b • v‖ ≤ r * s := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hb hv (norm_nonneg v) ((abs_nonneg b).trans hb)

theorem pair {f : Fin 2 → State} {r : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ r) : ‖∑ i, f i‖ ≤ 2 * r := by
  rw [Fin.sum_univ_two,two_mul]
  exact norm_add_le_of_le (hf 0) (hf 1)

variable {q : Chart} {x : Point} {ε P : ℝ}

private def tangentialCost (P : ℝ) := P + P*P + 2*(P*P)

private theorem tangential (b : SmallChange.Bounds q x ε P) (hε : ε ≤ 1)
    {f : Dir → State} (hf : ∀ j, ‖f j‖ ≤ P * ε^2) :
    ‖Corrected.tangential (c q x) f‖ ≤ tangentialCost P * ε^2 := by
  have hσ := b.sigma.trans (mul_le_of_le_one_right
    ((zero_le_one : (0:ℝ) ≤ 1).trans b.one) hε)
  have hside (i : Fin 2) := act (b.D i) (hf (.y i))
  refine (norm_add_le_of_le (norm_add_le_of_le (hf .t) (scale hσ (hf .a)))
    (pair hside)).trans_eq ?_
  unfold tangentialCost
  ring

private theorem spacing (b : SmallChange.Bounds q x ε P) :
    |(c q x).along (dJ q x)| ≤ (P + P*P) * ε := by
  rw [Column.Coeff.along,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (b.dJ .t (by nofun)) (mul_le_mul b.sigma b.dJa
    (abs_nonneg _) ((abs_nonneg _).trans b.sigma))).trans_eq (by ring)

private def numeratorCost (P : ℝ) := P*P + (P+P*P)*P + 2*(P*(P*P))

private theorem numerator (b : SmallChange.Bounds q x ε P) :
    ‖Corrected.numerator (c q x) (dR q x) (dJ q x)‖ ≤ numeratorCost P * ε^2 := by
  have hside (i : Fin 2) := scale (b.dJ (.y i) (by nofun)) (act (b.D i) b.R)
  refine (norm_sub_le_of_le (norm_sub_le_of_le (act b.M (b.dR .a))
    (scale (spacing b) b.R)) (pair hside)).trans_eq ?_
  unfold numeratorCost
  ring

private def bracketCost (P : ℝ) :=
  P*P + tangentialCost P + tangentialCost P + numeratorCost P

private theorem bracket_le (b : SmallChange.Bounds q x ε P) (hε : ε ≤ 1)
    (h : Smooth q x) (hj : q.J x ≤ 1) :
    ‖bracket q x‖ ≤ bracketCost P * ε^2 := by
  have hJ : |(c q x).J| ≤ 1 := by
    change |q.J x| ≤ 1
    rwa [abs_of_pos h.valid.positive]
  have hV := norm_add_le_of_le (act b.M (b.dV .a))
    (scale hJ (tangential b hε b.dV))
  refine (norm_add_le_of_le (norm_add_le_of_le (scale hJ hV)
    (scale hJ (tangential b hε b.dR))) (numerator b)).trans_eq ?_
  unfold bracketCost
  ring

variable {L d : ℝ} {u : Col}

/-- The tilt costs one inverse power of ε. Its accompanying vector
has size ε², so the product still gains one power. -/
private theorem tilt {k : ℝ} {v : State} {s : ℝ}
    (hε : 0 < ε) (hk : |k| ≤ L/ε*d) (hv : ‖v‖ ≤ s*ε^2) :
    ‖k • v‖ ≤ L*s*ε*d := by
  refine (scale hk hv).trans_eq ?_
  field_simp
  ring

private theorem Y_le (b : SmallChange.Bounds q x ε P) (hε : 0 < ε) (he : ε ≤ 1)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hw : ‖(u.v,u.w)‖ ≤ L*d) (hk : ∀ i, |u.k i| ≤ L/ε*d) (i : Fin 2) :
    ‖(c q x).Y u i‖ ≤ (L+L*P)*d := by
  have hP := (zero_le_one : (0:ℝ) ≤ 1).trans b.one
  have hw' := (norm_le_pi_norm u.w i).trans ((norm_snd_le (u.v,u.w)).trans hw)
  have hk' := (tilt hε (hk i) b.V).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg hL hP) he) hd)
  rw [add_mul]
  exact norm_sub_le_of_le hw' hk'

private def columnCost (P L : ℝ) := P*L + 2*(P*(L+L*P) + L*(P*P))

private theorem column_le (b : SmallChange.Bounds q x ε P) (hε : 0 < ε) (he : ε ≤ 1)
    (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hw : ‖(u.v,u.w)‖ ≤ L*d) (hk : ∀ i, |u.k i| ≤ L/ε*d) (j : Dir) :
    ‖(c q x).T u ((base q).change x j)‖ ≤ columnCost P L*ε*d := by
  have hV (i : Fin 2) : ‖(c q x).C i (((base q).change x j).V)‖ ≤ P*P*ε^2 :=
    (act (b.C i) (b.dV j)).trans_eq (mul_assoc _ _ _).symm
  have hside (i : Fin 2) := norm_sub_le_of_le
    (act (b.dC j i) (Y_le b hε he hL hd hw hk i)) (tilt hε (hk i) (hV i))
  have hv := (norm_fst_le (u.v,u.w)).trans hw
  refine (norm_add_le_of_le (act (b.dM j) hv) (pair hside)).trans_eq ?_
  unfold columnCost
  ring

/-- Both estimates hold in the same pressure units and stay uniform as
the spacing tends to zero. The comparison constant L relates the raw
column to a size d measured by the corrected energy. -/
theorem bounds (P L : ℝ) (hL : 0 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      0 < ε → ε ≤ 1 → Smooth q x → q.J x ≤ 1 → SmallChange.Bounds q x ε P →
      ‖Top.bracket q x‖ ≤ C * ε^2 ∧
      ∀ (u : Col) (d : ℝ), 0 ≤ d → ‖(u.v,u.w)‖ ≤ L*d →
        (∀ i, |u.k i| ≤ L/ε*d) → ∀ j, ‖(c q x).T u ((base q).change x j)‖ ≤ C*ε*d := by
  let C := max 1 (max (bracketCost P) (columnCost P L))
  have hC : max (bracketCost P) (columnCost P L) ≤ C := le_max_right _ _
  refine ⟨C,le_max_left _ _,?_⟩
  intro q x ε hε he h hj b
  refine ⟨(bracket_le b he h hj).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans hC) (sq_nonneg _)),?_⟩
  intro u d hd hw hk j
  exact (column_le b hε he hL hd hw hk j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hε.le) hd)

end MHDFourCusp.MHD.PressureWord.SmallBracket
end
