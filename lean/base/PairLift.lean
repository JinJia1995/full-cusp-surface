import LowerPair
import LowerIntegral
import PairState
import PairField
import LocalLower

/-!
# Recovering the full local source estimate from the central Q integral

The hypotheses on the multiplier and the coefficient derivatives
contain no bound for a commuted source or a spatial flux.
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

structure LowerConditions (center : Set Ω)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε (testedCost M H)) (L τ : ℝ) : Prop where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν
  compress : ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀
  drift : ∀ z, DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
    (lines e t a y b q r [] (X τ z)) L
  matrix : ∀ z, ((multiplier.data h).points e t a y b q r (X τ) z).ErrorBounds L H k.δ

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {L₁ Ce Cq W₀ : ℝ}
include w

set_option maxHeartbeats 1800000 in
theorem local_from_q (k : Costs d N c R ε (testedCost M H))
    (ht : τ ∈ Icc t₀ t₁) (hy : ∀ i, y i ≠ t)
    (hc : MeasurableSet center) (hδ : 0 < jδ) (hex : ∀ z, z ∉ center → jδ ≤ J τ z)
    (hL : 1 ≤ L₁) (hE : 0 ≤ Ce) (hb : ∀ z, LowerBounds (b.coeff (q (X τ z))) (S (q (X τ z)))
      ((b.coeff (q (X τ z))).D₀ (fun n => deriv (lineSymm e t a y S q (X τ z) n) 0))
      (lineChange e t a y b q (X τ z)) L₁)
    (he : ∀ α : List κ, α.length ≤ N → Integrable (fun z => rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))) ∂m) ≤
        Ce * (μ τ) ^ (-(8:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2)
    (hq : (∫ z, coreQ center d N (μ τ) e t a y b q r (X τ) z ∂m) ≤
      Cq * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
        μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2))
    (ha : 2 * L * H ≤ k.A₀) (hg : mqCost L₁ H ^ 2 * Cq ≤ k.G)
    (hw : ((lowWords κ N).card : ℝ) * ((lowerProductCost ι L₁ + outerCost ι L₁ jδ) * (3 + Ce + (Fintype.card ι : ℝ))) ≤
      k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H - W₀)
    (s : LowerConditions center d N e t a y X q r φ b S η χ l U A U₀ f k L τ) :
    Nonempty (LocalData m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ W₀ τ) := by
  let p := (s.multiplier.data s.h).points e t a y b q r (X τ)
  have link := s.multiplier.links s.h (zero_lt_one.trans_le k.param.nu_large)
  have hm := w.slab.pos τ ht
  have hcst : 0 ≤ (lowerProductCost ι L₁ + outerCost ι L₁ jδ) :=
    add_nonneg (lowerProductCost_nonneg ι hL) (outerCost_nonneg ι hL hδ)
  obtain ⟨hir,hr⟩ := w.j_sum_integral ht hy hcst hE he
  have hnn : 0 ≤ (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2) :=
    mul_nonneg (Real.rpow_nonneg hm.le _) (sq_nonneg _)
  have hpay : 0 ≤ ((lowWords κ N).card : ℝ) * ((lowerProductCost ι L₁ + outerCost ι L₁ jδ) * (3 + Ce + (Fintype.card ι : ℝ))) := by positivity
  have hrest := hr.trans (mul_le_mul hw (le_add_of_nonneg_right (sq_nonneg ε))
    hnn (hpay.trans hw))
  have heq := w.zy_integral ht s.h p link hc (fun _ => rfl)
  dsimp only at heq
  rw [heq] at hq
  have hsrc := state_of_core (m := m) (center := center) (d := d) (N := N) (t := t)
    (q := fun z α => qField e t a y b q r α (X τ z))
    (v := fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν (p z))
    (g := fun z => localLower e t a y b q r S (X τ z) k.ν (p z))
    (rest := fun z α => jMajor (μ τ) (lowerProductCost ι L₁ + outerCost ι L₁ jδ) (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z))))
    hm (mqCost_nonneg hL w.test.metric) (sub_nonneg.mpr ha) hg
    (mul_nonneg (Real.rpow_nonneg hm.le (-(3:ℝ)/5)) (sq_nonneg (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)))
    (fun z α _ => w.lower_pair ht z (s.h z) (p z) (link z) rfl rfl hδ
      (hex z) (hb z) α)
    (w.q_integrable ht s.h hc) hq hir hrest
  obtain ⟨hs⟩ := hsrc
  exact ⟨⟨s.h,s.multiplier,s.compress,s.drift,s.matrix,hs⟩⟩

end Window
end
end Cusp.StripNorm
