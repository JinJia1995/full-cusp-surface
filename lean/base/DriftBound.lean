import PhysicalPoints
import SquareRoot

/-!
# The drift errors on a lower order column

Both drifts contain the same compression L(R). The transverse
transport leaves only terms carrying J after subtracting it. In the
longitudinal drift the additional sum dᵢ ∂ᵢJ carries √J. Converting this
factor to J is the only use of a positive lower bound on the spacing.
-/

namespace Cusp.StripNorm
open Column Frame
noncomputable section

def driftCost (ι : Type*) [Fintype ι] (M ρ : ℝ) : ℝ :=
  (2 + (Fintype.card ι : ℝ)) * M + (Fintype.card ι : ℝ) * M ^ 2 / Real.sqrt ρ

variable {M ρ : ℝ}

theorem driftCost_nonneg (ι : Type*) [Fintype ι] (hm : 0 ≤ M) (hr : 0 < ρ) :
    0 ≤ driftCost ι M ρ := by
  unfold driftCost
  exact add_nonneg (by positivity) (div_nonneg (by positivity) (Real.sqrt_pos.mpr hr).le)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the diagonal derivatives of the transverse speeds are needed. -/
structure DriftBounds (c : Coeff ι E) (m : Normal.Model ι E)
    (F : Dir ι → Curve ι E) (M : ℝ) : Prop where
  L : |m.L c.V| ≤ M
  sigma : |TransportFlux.dσ F| ≤ M
  dd : ∀ i, |TransportFlux.dd F i| ≤ M
  d : ∀ i, |c.d i| ≤ M
  dJ : ∀ i, |TransportFlux.dJ F (.y i)| ≤ M * Real.sqrt c.J

namespace DriftBounds
open TransportFlux

variable {c : Coeff ι E} {m : Normal.Model ι E} {F : Dir ι → Curve ι E}
  (h : DriftBounds c m F M)
include h

theorem spacing_sum (hr : 0 < ρ) (hj : ρ ≤ c.J) (hm : 0 ≤ M) :
    |∑ i, c.d i * TransportFlux.dJ F (.y i)| ≤
      (Fintype.card ι : ℝ) * M ^ 2 / Real.sqrt ρ * c.J := by
  have hs : (∑ i, |c.d i|) ≤ (Fintype.card ι : ℝ) * M := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.d i))
  refine (SquareRoot.transverse_drift Finset.univ c.d (fun i => TransportFlux.dJ F (.y i))
    hr hj hm hs (fun i _ => h.dJ i)).trans_eq ?_
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  ring

theorem longitudinal (hr : 0 < ρ) (hj : ρ ≤ c.J) (hm : 0 ≤ M) :
    |c.J * (m.L c.V - dσ F) + ∑ i, c.d i * TransportFlux.dJ F (.y i)| ≤ driftCost ι M ρ * c.J := by
  have hj0 := hr.le.trans hj
  have hd : |m.L c.V - dσ F| ≤ M + M := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add h.L ((abs_neg _).le.trans h.sigma))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hj0]
  refine (add_le_add (mul_le_mul_of_nonneg_left hd hj0) (h.spacing_sum hr hj hm)).trans ?_
  unfold driftCost
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hm) hj0]

theorem transverse (hr : 0 < ρ) (hj : ρ ≤ c.J) (hm : 0 ≤ M) :
    |c.J * (m.L c.V - ∑ i, TransportFlux.dd F i)| ≤ driftCost ι M ρ * c.J := by
  have hj0 := hr.le.trans hj
  have hs : |∑ i, TransportFlux.dd F i| ≤ (Fintype.card ι : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.dd i))
  rw [abs_mul, abs_of_nonneg hj0, mul_comm c.J]
  apply mul_le_mul_of_nonneg_right _ hj0
  rw [sub_eq_add_neg]
  refine ((abs_add_le _ _).trans (add_le_add h.L ((abs_neg _).le.trans hs))).trans ?_
  unfold driftCost
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  linarith only [hm]

end DriftBounds

/-- Neither drift error has a fixed sign. Apply the cutoff only
after bounding the sum by a nonnegative quantity. -/
theorem cutoff_drifts {χ A B D J X Y : ℝ}
    (hc : χ ^ 2 ≤ 1) (ha : |A| ≤ D * J) (hb : |B| ≤ D * J)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    χ ^ 2 * (A * X + B * Y) ≤ D * (J * (X + Y)) := by
  have hj := (abs_nonneg _).trans ha
  have hw : A * X + B * Y ≤ D * J * (X + Y) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) hx)
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) hy)
  rw [← mul_assoc D]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
    (mul_le_of_le_one_left (mul_nonneg hj (add_nonneg hx hy)) hc)

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Ω T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {center : Set Ω} {χ : Ω → ℝ}

/-- Use the common compression of the physical graph in both
components. The final spacing is the one in the multiplier jet. -/
theorem MultiplierData.drift_bound (u : MultiplierData f center χ) (Y : Ω → D) (z : Ω)
    (h : AtPoint e t a y b q r φ l U A U₀ S (Y z))
    (g : LowLink e t a y b q r S η (Y z) ν (u.points e t a y b q r Y z))
    (hr : 0 < ρ) (hj : ρ ≤ (b.coeff (q (Y z))).J) (hc : χ z ^ 2 ≤ 1) (hm : 0 ≤ M)
    (hd : DriftBounds (b.coeff (q (Y z))) (b.model (q (Y z)))
      (lines e t a y b q r [] (Y z)) M) (v : E) (y₀ : ℝ) :
    let p := u.points e t a y b q r Y z
    p.χ ^ 2 * ((p.j.drift - p.lam) * f.sq p.j.k v + (p.dy - p.lam) * y₀ ^ 2) ≤
      driftCost ι M ρ * (p.j.J p.j.t p.j.a * (f.sq p.j.k v + y₀ ^ 2)) := by
  let p := u.points e t a y b q r Y z
  let c := b.coeff (q (Y z))
  let m := b.model (q (Y z))
  let F := lines e t a y b q r [] (Y z)
  have hl : p.j.drift - p.lam = c.J * (m.L c.V - TransportFlux.dσ F) +
      ∑ i, c.d i * TransportFlux.dJ F (.y i) := by
    have he := g.longitudinal_compression h []
    rw [add_assoc] at he
    exact sub_eq_of_eq_add (he.trans (add_comm _ _))
  have ht := u.drift_difference z h []
  dsimp only
  rw [hl, ht, g.center.1]
  exact cutoff_drifts hc (hd.longitudinal hr hj hm) (hd.transverse hr hj hm)
    (f.sq_nonneg _ _) (sq_nonneg _)

end
end Cusp.StripNorm
