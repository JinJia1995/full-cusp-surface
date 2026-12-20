import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The low order multiplier in Section 10

Fix the transverse label. The coefficient fields A, B, Q stand for A₀, A₀M,
A₀M² in a real normed space E, for instance a space of linear operators.
The proof only differentiates scalar multiples of these three fields.
There is no commutation assumption on any pair of matrices.
-/

namespace Cusp.Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact remainder at a point. Here h = νω and h' = νω'. -/
noncomputable def remainder (J Jt Ja σ σa h h' : ℝ) (A B At Aa Bt Ba Qa : E) : E :=
  (-h * (Jt + σ * Ja)) • B - h • Qa +
    J • ((At - h • Bt) + σ • (Aa - h • Ba - h' • B) + σa • (A - h • B))

/-- Equation (matrix). Only the normal derivative of Q is needed.
The cutoff ω depends on the normal label alone. -/
theorem matrix {t a Jt Ja σa ω' : ℝ} (ν : ℝ)
    {J σ : ℝ → ℝ → ℝ} {ω : ℝ → ℝ} {A B Q : ℝ → ℝ → E}
    {At Aa Bt Ba Qa : E}
    (dJt : HasDerivAt (fun s => J s a) Jt t) (dJa : HasDerivAt (J t) Ja a)
    (dσa : HasDerivAt (σ t) σa a) (dω : HasDerivAt ω ω' a)
    (dAt : HasDerivAt (fun s => A s a) At t) (dAa : HasDerivAt (A t) Aa a)
    (dBt : HasDerivAt (fun s => B s a) Bt t) (dBa : HasDerivAt (B t) Ba a)
    (dQa : HasDerivAt (Q t) Qa a) :
    deriv (fun s => J s a • (A s a - (ν * ω a) • B s a)) t +
      deriv (fun b => (J t b * σ t b) • (A t b - (ν * ω b) • B t b) +
        (B t b - (ν * ω b) • Q t b)) a =
      (Jt + σ t a * Ja) • A t a + Ba - (ν * ω') • Q t a +
        remainder (J t a) Jt Ja (σ t a) σa (ν * ω a) (ν * ω')
          (A t a) (B t a) At Aa Bt Ba Qa := by
  have dh := dω.const_mul ν
  have time := dJt.smul (dAt.sub (dBt.const_smul (ν * ω a)))
  have normal := ((dJa.mul dσa).smul (dAa.sub (dh.smul dBa))).add (dBa.sub (dh.smul dQa))
  rw [time.deriv, normal.deriv]
  unfold remainder
  module

theorem bound_smul {x X Z : ℝ} {z : E}
    (hx : |x| ≤ X) (hz : ‖z‖ ≤ Z) : ‖x • z‖ ≤ X * Z := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hx hz (norm_nonneg _) ((abs_nonneg _).trans hx)

omit [NormedSpace ℝ E] in
theorem bound_add {u v : E} {U V : ℝ}
    (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) : ‖u + v‖ ≤ U + V :=
  (norm_add_le _ _).trans (add_le_add hu hv)

omit [NormedSpace ℝ E] in
theorem bound_sub {u v : E} {U V : ℝ}
    (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) : ‖u - v‖ ≤ U + V :=
  (norm_sub_le _ _).trans (add_le_add hu hv)

/-- Equation (remainder), with the same constant 6L³ in both terms.
L bounds the coefficient fields and the derivatives occurring in the error.
The derivative of the cutoff costs ν in the term with a factor J. -/
theorem remainder_bound {J Jt Ja σ σa ω ω' ν δ L : ℝ} {A B At Aa Bt Ba Qa : E}
    (hJ : 0 ≤ J) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hsmall : 2 * ν * δ ≤ 1)
    (hω : |ω| ≤ 2 * δ) (hω' : |ω'| ≤ 1)
    (hL : 1 ≤ L) (hJt : |Jt| ≤ L) (hJa : |Ja| ≤ L) (hσ : |σ| ≤ L) (hσa : |σa| ≤ L)
    (hA : ‖A‖ ≤ L) (hB : ‖B‖ ≤ L) (hAt : ‖At‖ ≤ L) (hAa : ‖Aa‖ ≤ L)
    (hBt : ‖Bt‖ ≤ L) (hBa : ‖Ba‖ ≤ L) (hQa : ‖Qa‖ ≤ L) :
    ‖remainder J Jt Ja σ σa (ν * ω) (ν * ω') A B At Aa Bt Ba Qa‖ ≤
      6 * L^3 * ν * δ + 6 * L^3 * (1 + ν) * J := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hh : |ν * ω| ≤ 2 * ν * δ := by
    rw [abs_mul, abs_of_nonneg hν]
    exact (mul_le_mul_of_nonneg_left hω hν).trans_eq (by ring)
  have hh₁ := hh.trans hsmall
  have hh' : |ν * ω'| ≤ ν := by
    rw [abs_mul, abs_of_nonneg hν]
    exact (mul_le_mul_of_nonneg_left hω' hν).trans_eq (mul_one _)
  have hd : |Jt + σ * Ja| ≤ L + L * L := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hJt (mul_le_mul hσ hJa (abs_nonneg _) hL₀)
  have hd' : |-(ν * ω) * (Jt + σ * Ja)| ≤ 2 * ν * δ * (L + L * L) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hh hd (abs_nonneg _) ((abs_nonneg _).trans hh)
  have free := bound_sub (bound_smul hd' hB) (bound_smul hh hQa)
  have time := bound_sub hAt (bound_smul hh₁ hBt)
  have normal := bound_sub (bound_sub hAa (bound_smul hh₁ hBa)) (bound_smul hh' hB)
  have adv := bound_add (bound_add time (bound_smul hσ normal))
    (bound_smul hσa (bound_sub hA (bound_smul hh₁ hB)))
  have weighted := bound_smul (abs_of_nonneg hJ).le adv
  have hL₂ := mul_le_mul_of_nonneg_right hL hL₀
  have hL₃ := mul_le_mul_of_nonneg_right hL₂ hL₀
  have hfree : 2 * L + 2 * L^2 + 2 * L^3 ≤ 6 * L^3 := by
    linarith only [hL₂, hL₃]
  have hbase : 2 * L + 4 * L^2 ≤ 6 * L^3 := by linarith only [hL₂, hL₃]
  have hcut : L^2 ≤ 6 * L^3 := by linarith only [hL₃, sq_nonneg L]
  apply (bound_add free weighted).trans
  linarith only [mul_le_mul_of_nonneg_right hfree (mul_nonneg hν hδ),
    mul_le_mul_of_nonneg_right hbase hJ, mul_le_mul_of_nonneg_right hcut (mul_nonneg hν hJ)]

end Cusp.Multiplier
