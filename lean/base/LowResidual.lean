import DriftBound
import PolarMask
import PolarSum
import LowBalance
import LowCost

/-!
# The lower order residual on a physical slice

Separate the common compression before estimating the two drifts.
The error from differentiating the normal matrix has a central part
and a part bounded by the same weighted density as the drifts.
Keep the other source and divergence terms signed in the finite sum.
-/

namespace Cusp.StripNorm.MultiplierData
open Frame Set
noncomputable section

/-- Only the coefficients of the same full square are combined. -/
theorem combine_residual {w A B C D X P U V : ℝ}
    (hd : w * (A + B) ≤ V * X) (hm : w * (C + D) ≤ P + U * X) :
    w * (A + B + C + D) ≤ P + (U + V) * X := by
  rw [add_assoc (A + B), mul_add, add_mul, ← add_assoc P, add_comm (w * (A + B))]
  exact add_le_add hm hd

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Ω T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {center : Set Ω} {χ : Ω → ℝ} {ρ M H ν δ j₀ : ℝ}
  (u : MultiplierData f center χ) (Y : Ω → D) (z : Ω)
  (h : AtPoint e t a y b q r φ l U A U₀ S (Y z))
  (g : LowLink e t a y b q r S η (Y z) ν (u.points e t a y b q r Y z))
  (hr : 0 < ρ) (hj : ρ ≤ (b.coeff (q (Y z))).J) (hc : χ z ^ 2 ≤ 1) (hm : 0 ≤ M)
  (hd : DriftBounds (b.coeff (q (Y z))) (b.model (q (Y z)))
    (lines e t a y b q r [] (Y z)) M)
  (hh : 1 ≤ H) (he : (u.points e t a y b q r Y z).ErrorBounds M H δ)
  (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hs : 2 * ν * δ ≤ 1)
  (hj₀ : 0 < j₀) (hout : z ∉ center → j₀ ≤ (b.coeff (q (Y z))).J)
include h g hr hj hc hm hd hh he hν hδ hs hj₀ hout

/-- The central indicator selects which part of the matrix estimate
to use. The lower bound j₀ is required only off the central strip. -/
theorem residual_le (v : E) (y₀ : ℝ) :
    let p := u.points e t a y b q r Y z
    p.residual ν v y₀ ≤
      LowTest.Point.errorConstant M H * ν * δ * (p.x2 v + p.y2 v y₀) +
      2 * M * H * (p.x2 v + Real.sqrt (p.x2 v) * Real.sqrt (p.y2 v y₀)) +
      volumeCost ι M H ν δ j₀ ρ * (p.j.J p.j.t p.j.a * (f.sq p.j.k v + y₀ ^ 2)) := by
  let p := u.points e t a y b q r Y z
  have split : p.θ = 1 ∨ (p.θ = 0 ∧ j₀ ≤ p.j.J p.j.t p.j.a) := by
    change center.indicator (fun _ => (1 : ℝ)) z = 1 ∨
      (center.indicator (fun _ => (1 : ℝ)) z = 0 ∧ _)
    by_cases hz : z ∈ center
    · exact Or.inl (indicator_of_mem hz _)
    · exact Or.inr ⟨indicator_of_not_mem hz _, (hout hz).trans_eq g.center.1.symm⟩
  exact combine_residual (u.drift_bound Y z h g hr hj hc hm hd v y₀)
    (p.matrix_bound he hh (g.Ba_cancel h) hν hδ hs hm hc hj₀ split v y₀)

variable [Fintype κ] [DecidableEq κ]

/-- The two central lengths use exactly the weights of the lower
order balance. The volume term keeps its spacing factor, so the
weighted sum can be compared with the full strip norm. -/
theorem errors_le (ψ : D → ℝ) (d N : ℕ) :
    let p := u.points e t a y b q r Y z
    let v := lowColumns e t a y b q r φ ψ S (Y z) ν p
    let x := v.x (lowWords κ N) (lowPower d t) ρ
    let y₀ := v.y (lowWords κ N) (lowPower d t) ρ
    v.errors (lowWords κ N) (lowPower d t) ρ ν ≤
      LowTest.Point.errorConstant M H * ν * δ * (x ^ 2 + y₀ ^ 2) +
      2 * M * H * (x ^ 2 + x * y₀) +
      volumeCost ι M H ν δ j₀ ρ * Orders.weighted (lowWords κ N) (lowPower d t) ρ
        (fun i => v.p.j.J v.p.j.t v.p.j.a * (f.sq v.p.j.k (v.Z i) + (v.Y i) ^ 2)) +
      Orders.weighted (lowWords κ N) (lowPower d t) ρ v.other := by
  let p := u.points e t a y b q r Y z
  let v := lowColumns e t a y b q r φ ψ S (Y z) ν p
  have hA : 0 ≤ 2 * M * H := mul_nonneg (mul_nonneg zero_le_two hm) (zero_le_one.trans hh)
  refine v.errors_le (lowWords κ N) (lowPower d t) ρ (ν := ν)
    (D := LowTest.Point.errorConstant M H * ν * δ) (W := volumeCost ι M H ν δ j₀ ρ)
    v.other hr.le hA ?_
  intro i _
  exact add_le_add (u.residual_le Y z h g hr hj hc hm hd hh he hν hδ hs hj₀ hout
    (v.Z i) (v.Y i)) le_rfl

end
end Cusp.StripNorm.MultiplierData
