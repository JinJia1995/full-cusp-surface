import LowerCancel
import LowerProduct
import LowerPoint
import PairCenter
import PairOuter
import LowBoundary

/-!
# The local estimate inside and outside the central strip

The interior test sees only the orthogonal part of Z. Outside the
center we put back one factor J by using the exterior lower bound.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}
namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w
variable {ν L₁ : ℝ}

set_option maxHeartbeats 1600000 in
omit [CompactSpace Ω] [Fintype κ] [DecidableEq κ] [Nonempty Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem lower_pair (ht : τ ∈ Icc t₀ t₁) (z : Ω)
    (h : AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : LowTest.Point f) (g : LowLink e t a y b q r S η (X τ z) ν p)
    (hχ : p.χ = χ z) (hθ : p.θ = center.indicator (fun _ => 1) z)
    (hδ : 0 < jδ) (hex : z ∉ center → jδ ≤ J τ z)
    (hb : LowerBounds (b.coeff (q (X τ z))) (S (q (X τ z)))
      ((b.coeff (q (X τ z))).D₀ (fun n => deriv (lineSymm e t a y S q (X τ z) n) 0))
      (lineChange e t a y b q (X τ z)) L₁)
    (α : List κ) :
    localLower e t a y b q r S (X τ z) ν p α ≤
      Real.sqrt (p.x2 ((b.coeff (q (X τ z))).Z (column (mixed e α (q-r) (X τ z))))) *
        (mqCost L₁ H * Real.sqrt (center.indicator (fun v =>
          ‖qField e t a y b q r α (X τ v)‖^2) z)) +
      jMajor (μ τ) (lowerProductCost ι L₁ + outerCost ι L₁ jδ) (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z))) := by
  let c := b.coeff (q (X τ z))
  let u := mixed e α (q-r) (X τ z)
  let v := fun i => mixed e (y i :: α) (q-r) (X τ z)
  let E₁ := rowError c (lineData e t a y q r α (X τ z))
  have hJ : c.J = J τ z := w.spacing τ ht z
  have hj : 0 ≤ c.J := (w.slab.jpos τ ht z).le.trans_eq hJ.symm
  have hu : c.J ≤ 1 := hJ.trans_le (w.slab.upper τ ht z)
  have hm := w.slab.pos τ ht
  have h1 := (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  have hc : p.χ^2 ≤ 1 := by
    rw [hχ]
    exact pow_le_one₀ (w.range z).1 (w.range z).2
  have htst := w.multiplier_half τ ht z
  have hd := outerCost_nonneg ι hb.one hδ
  have hq : p.χ^2 * mqField e t a y b q r S η α (X τ z) ≤
      Real.sqrt (p.x2 ((b.coeff (q (X τ z))).Z (column (mixed e α (q-r) (X τ z))))) *
        (mqCost L₁ H * Real.sqrt (center.indicator (fun v =>
          ‖qField e t a y b q r α (X τ v)‖^2) z)) +
      c.J * (outerCost ι L₁ jδ * ‖u‖ * (‖u‖ + Real.sqrt (rawSquare E₁))) := by
    by_cases hz : z ∈ center
    · rw [Set.indicator_of_mem hz] at hθ
      rw [Set.indicator_of_mem hz, Real.sqrt_sq (norm_nonneg _)]
      exact (g.mq_center htst hc hθ hb.one hb.normal hb.metric w.test.metric
        (fun u => (w.test.form _ (w.here τ ht z) u).reverse) α).trans
        (le_add_of_nonneg_right (mul_nonneg hj (mul_nonneg (mul_nonneg hd (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))))
    · rw [Set.indicator_of_not_mem hz, Real.sqrt_zero, mul_zero, mul_zero, zero_add]
      exact hb.mq_outer htst hc hδ ((hex hz).trans_eq hJ.symm) u E₁
  have hbound := combine_j hm h1 hj hu hc (lowerProductCost_nonneg ι hb.one) hd
    (norm_nonneg u) (rawSquare_nonneg E₁) (sq_nonnegative v)
    (hb.product htst u v E₁) hq
  refine (g.lower_cancel h α).trans_le ?_
  rw [← hJ]
  have hdir : (fun i => lineData e t a y q r α (X τ z) (.y i)) = fun i => column (v i) := by
    funext i
    change column (directional e (y i) (mixed e α (q-r)) (X τ z)) = _
    exact congrArg column (congrFun (ValueRate.commute e (y i) α (f := q-r)
      (w.graph.sub w.ref)) (X τ z))
  rw [hdir]
  exact hbound

end Window
end
end Cusp.StripNorm
