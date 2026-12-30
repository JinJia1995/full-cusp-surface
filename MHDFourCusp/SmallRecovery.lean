import MHDFourCusp.SmallBracket
import MHDFourCusp.SmallCoefficient

/-!
# Recovering the physical columns without losing a pressure unit

Writing kᵢ/J as the pressure row applied to the corrected column
costs one inverse power of ε. In Yᵢ the lost power is restored by
R, and in wᵢ by V. After subtracting the two transverse terms from
Z we invert the normal matrix on the kernel of the unscaled row.
Thus the bound for (v,w) is uniform in both ε and J.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallCoefficient
open Cusp Top
open PressureRows (Eigen Chart)
open PressureEnergy (Col Coeff)
open SmallBracket (act scale pair)

variable {e : Eigen} {K : Set Q} {q : Chart} {x : Point} {M H P ε r : ℝ}

def radius (q : Chart) (α : Word) (x : Point) (H : ℝ) :=
  Real.sqrt (H * Top.normSq q α x)

theorem radius_nonneg (q : Chart) (α : Word) (x : Point) (H : ℝ) :
    0 ≤ radius q α x H := Real.sqrt_nonneg _

theorem radius_bounds (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hk : state q x ∈ K) (α : Word) :
    ‖Top.Z q α x‖ ≤ radius q α x H ∧ ∀ i, ‖Top.B q α i x‖ ≤ radius q α x H := by
  have hs : ‖Z q α x‖^2 + Equivalence.sq (fun i => B q α i x) ≤ H * normSq q α x :=
    (LocalState.metric (g.form _ hk) (Z q α x) (fun i => B q α i x)).reverse
  constructor
  · exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right
      (Equivalence.sq_nonnegative _)).trans hs)
  intro i
  have hi : ‖B q α i x‖^2 ≤ Equivalence.sq (fun j => B q α j x) :=
    Finset.single_le_sum (f := fun j => ‖B q α j x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (hi.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hs))

def recoveryCost (M P : ℝ) :=
  max P (max (Real.sqrt M * (1 + 2*P*(1 + P^2))) (1 + 2*P^2))

theorem recoveryCost_one (M P : ℝ) : 1 ≤ recoveryCost M P :=
  le_max_of_le_right (le_max_of_le_right (le_add_of_nonneg_right (by positivity)))

theorem recoveryCost_nonneg (M P : ℝ) : 0 ≤ recoveryCost M P :=
  zero_le_one.trans (recoveryCost_one M P)

/-- The loss of ε⁻¹ concerns kᵢ/J itself. Multiplication by J does
not require any lower bound on J. -/
theorem ratio_le (h : Smooth q x) (p : SmallChange.Bounds q x ε P)
    (α : Word) (i : Fin 2) (hb : ‖B q α i x‖ ≤ r) :
    |(field q α x).k i / q.J x| ≤ P / ε * r := by
  rw [h.ratio α i,abs_neg,← Real.norm_eq_abs]
  exact ((c q x).ℓ.le_of_opNorm_le p.ell _).trans
    (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans p.ell))

private theorem restore {a : ℝ} {v : State} (he : 0 < ε)
    (ha : |a| ≤ P / ε * r) (hv : ‖v‖ ≤ P * ε) : ‖a • v‖ ≤ P^2 * r := by
  refine (scale ha hv).trans_eq ?_
  field_simp
  ring

private theorem transverse_recovery {u : Col} {b : Coeff} (he : 0 < ε)
    (hj : 0 < b.J) (hu : b.J ≤ 1) (hr : ‖b.R‖ ≤ P * ε) (hv : ‖b.V‖ ≤ P * ε)
    (i : Fin 2) (hb : ‖Corrected.B b u i‖ ≤ r) (ha : |u.k i / b.J| ≤ P / ε * r) :
    |u.k i| ≤ P / ε * r ∧ ‖b.Y u i‖ ≤ (1 + P^2) * r ∧
      ‖u.w i‖ ≤ (1 + 2*P^2) * r := by
  have hk : |u.k i| ≤ P / ε * r := by
    calc
      |u.k i| = |u.k i / b.J| * b.J := by rw [abs_div,abs_of_pos hj,div_mul_cancel₀ _ hj.ne']
      _ ≤ |u.k i / b.J| := mul_le_of_le_one_right (abs_nonneg _) hu
      _ ≤ P / ε * r := ha
  have hy : ‖b.Y u i‖ ≤ (1 + P^2) * r := by
    have h := norm_add_le_of_le hb (restore he ha hr)
    rw [Corrected.B,sub_add_cancel] at h
    exact h.trans_eq (by ring)
  refine ⟨hk,hy,?_⟩
  have h := norm_add_le_of_le hy (restore he hk hv)
  rw [Column.Coeff.Y,sub_add_cancel] at h
  exact h.trans_eq (by ring)

private theorem normal_recovery (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (he : 0 < ε) (hs : q.e = e.scaled ε) (h : Smooth q x)
    (hk : state q x ∈ K) (hj : q.J x ≤ 1) (α : Word) :
    ‖(field q α x).v‖ ≤ Real.sqrt M * ‖(c q x).M (field q α x).v‖ := by
  obtain ⟨δ,hδ,hh⟩ := g.estimates
  obtain ⟨hb,hi⟩ := hh _ hk h.valid.positive.le hj
  have hv := h.gauge_V α
  rw [hs] at hv
  change ε⁻¹ * e.ℓ (field q α x).v = 0 at hv
  have hv' := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero he.ne')
  have hg := (hb.normal_sq (u := field q α x) hδ hi hv').reverse
  have ht := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (zero_le_one.trans g.major),
    Real.sqrt_sq (norm_nonneg _)] at ht
  change _ ≤ Real.sqrt M * ‖((symbols q.e).coeff (state q x)).M (field q α x).v‖
  rw [hs]
  exact ht

private theorem subtract_transverse {u : Col} {b : Coeff} (hc : ∀ i, ‖b.C i‖ ≤ P)
    (hz : ‖b.Z u‖ ≤ r) (hy : ∀ i, ‖b.Y u i‖ ≤ (1 + P^2) * r) :
    ‖b.M u.v‖ ≤ (1 + 2*P*(1 + P^2)) * r := by
  have h := norm_sub_le_of_le hz (pair (fun i => act (hc i) (hy i)))
  rw [Column.Coeff.Z,add_sub_cancel_right] at h
  exact h.trans_eq (by ring)

/-- Both recovered state columns are uniform. Only the tilt retains
the inverse power of ε from the pressure row. -/
theorem recover (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : q.e = e.scaled ε) (h : Smooth q x)
    (hk : state q x ∈ K) (hj : q.J x ≤ 1) (p : SmallChange.Bounds q x ε P) (α : Word) :
    let u := field q α x
    let r := radius q α x H
    ‖(u.v,u.w)‖ ≤ recoveryCost M P * r ∧ ∀ i, |u.k i| ≤ recoveryCost M P / ε * r := by
  intro u r
  obtain ⟨hz,hb⟩ := radius_bounds g hk α
  have hr : 0 ≤ r := radius_nonneg _ _ _ _
  have hP := zero_le_one.trans p.one
  have hv : ‖(c q x).V‖ ≤ P * ε :=
    p.V.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le he' (by decide : 2 ≠ 0)) hP)
  have ht (i : Fin 2) := transverse_recovery (u := u) (b := c q x) he h.valid.positive hj
    p.R hv i (hb i) (ratio_le h p α i (hb i))
  have hn := subtract_transverse (u := u) (b := c q x) p.C hz (fun i => (ht i).2.1)
  have hm : Real.sqrt M * (1 + 2*P*(1 + P^2)) ≤ recoveryCost M P :=
    le_max_of_le_right (le_max_left _ _)
  have hw : 1 + 2*P^2 ≤ recoveryCost M P := le_max_of_le_right (le_max_right _ _)
  have hL : P ≤ recoveryCost M P := le_max_left _ _
  constructor
  · rw [Prod.norm_def,max_le_iff]
    constructor
    · refine (normal_recovery g he hs h hk hj α).trans ?_
      refine (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg M)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm hr
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (recoveryCost_nonneg _ _) hr)).mpr
      exact fun i => (ht i).2.2.trans (mul_le_mul_of_nonneg_right hw hr)
  intro i
  exact (ht i).1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hL he.le) hr)

end MHDFourCusp.MHD.PressureWord.SmallCoefficient
end
