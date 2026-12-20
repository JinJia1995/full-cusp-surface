import LowTest

/-!
# The normal multiplier error on a lower order column

The two terms without a spacing factor contain νω. Differentiating ω
costs ν only in a term that still has its factor J. We keep these two
costs separate when passing from the operator norm to the quadratic
form used for the energy.
-/

namespace Cusp.LowTest.Point

open Coercive
noncomputable section

variable {K V : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : Family K V}

/-- Bounds at a point for the coefficients and their indicated first
derivatives. The form B is A₀M and Qa is the normal derivative of A₀M².
No bound on the remainder or on the tested column is assumed. -/
structure ErrorBounds (p : Point f) (M H δ : ℝ) : Prop where
  J : 0 ≤ p.j.J p.j.t p.j.a
  Jt : |p.j.Jt| ≤ M
  Ja : |p.j.Ja| ≤ M
  σ : |p.j.σ p.j.t p.j.a| ≤ M
  σa : |p.j.σa| ≤ M
  A : ‖f.A p.j.k‖ ≤ M
  B : ‖LowTest.B f p.j.k‖ ≤ M
  At : ‖p.j.At‖ ≤ M
  Aa : ‖p.j.Aa‖ ≤ M
  Bt : ‖p.j.Bt‖ ≤ M
  Ba : ‖p.j.Ba‖ ≤ M
  Qa : ‖p.j.Qa‖ ≤ M
  ω : |p.j.ω p.j.a| ≤ 2 * δ
  ω' : |p.j.ω'| ≤ 1
  ambient : ∀ v, ‖v‖ ^ 2 ≤ H * f.sq p.j.k v

def errorConstant (M H : ℝ) := 6 * (max 1 M) ^ 3 * H

variable {M H δ ν : ℝ}

theorem ErrorBounds.constant_nonneg {p : Point f} (h : p.ErrorBounds M H δ) :
    0 ≤ errorConstant M H := by
  have hH : 0 < H := pos_of_mul_pos_left
    ((sq_pos_of_pos (norm_pos_iff.mpr (f.nonzero p.j.k))).trans_le (h.ambient _))
    (f.sq_nonneg _ _)
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  unfold errorConstant
  positivity

/-- Use the exact remainder in the multiplier expansion before
evaluating it on z. The two bounds are uniform in the cutoff width. -/
theorem ErrorBounds.norm_error {p : Point f} (h : p.ErrorBounds M H δ)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hsmall : 2 * ν * δ ≤ 1) :
    ‖p.j.error ν‖ ≤ 6 * (max 1 M) ^ 3 * ν * δ +
      6 * (max 1 M) ^ 3 * (1 + ν) * p.j.J p.j.t p.j.a := by
  have hm : M ≤ max 1 M := le_max_right _ _
  exact Multiplier.remainder_bound h.J hν hδ hsmall h.ω h.ω' (le_max_left _ _)
    (h.Jt.trans hm) (h.Ja.trans hm) (h.σ.trans hm) (h.σa.trans hm)
    (h.A.trans hm) (h.B.trans hm) (h.At.trans hm) (h.Aa.trans hm)
    (h.Bt.trans hm) (h.Ba.trans hm) (h.Qa.trans hm)

/-- Both contributions have the same constant depending only on M and H.
The estimate also holds at J = 0. -/
theorem error_bound (p : Point f) (h : p.ErrorBounds M H δ)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hsmall : 2 * ν * δ ≤ 1) (z : V) :
    |p.j.error ν z z| ≤ (errorConstant M H * ν * δ +
      errorConstant M H * (1 + ν) * p.j.J p.j.t p.j.a) * f.sq p.j.k z := by
  have he := h.norm_error hν hδ hsmall
  have hz : |p.j.error ν z z| ≤ ‖p.j.error ν‖ * ‖z‖ ^ 2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (p.j.error ν).le_opNorm₂ z z
  refine hz.trans ((mul_le_mul he (h.ambient z) (sq_nonneg _)
    ((norm_nonneg (p.j.error ν)).trans he)).trans_eq ?_)
  unfold errorConstant
  ring

end
end Cusp.LowTest.Point
