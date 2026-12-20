import LowDivergence
import LowSpatialLine
import ReducedSources

/-!
# Reduction to the local terms in the lower equations

The derivative of the normal flux is integrated before any absolute
value estimate is made. The cost of its integral multiplies ε² and can
be included in the same coefficient as the lower order volume terms.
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

structure LocalData (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε (testedCost M H)) (L jδ W₀ τ : ℝ) where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν
  compress : ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀
  drift : ∀ z, DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
    (lines e t a y b q r [] (X τ z)) L
  matrix : ∀ z, ((multiplier.data h).points e t a y b q r (X τ) z).ErrorBounds L H k.δ
  state : StateSources m d N t (μ τ) (k.A₀ - 2 * L * H) k.G
    (μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    ((k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H - W₀) *
      (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))
      (fun z => localLower e t a y b q r S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {cut : Ω → ℝ} {face : ι → Ω → Ω → Prop} {D₂ V₀ : ℝ}
include w

set_option maxHeartbeats 1400000 in
theorem restore_state (k : Costs d N c R ε (testedCost M H))
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁)
    (hcut : Continuous cut) (ht : τ ∈ Icc t₀ t₁)
    (hη : ∀ z, ContDiffAt ℝ 1 η (X τ z)) (hD : 0 ≤ D₂)
    (boundary : ∀ α : List κ, α.length ≤ N →
      (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₂ * ε^2)
    (hs : Nonempty (LocalData m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ (V₀ + ((lowWords κ N).card : ℝ) * D₂) τ)) :
    Nonempty (StateData m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ V₀ τ) := by
  obtain ⟨s⟩ := hs
  obtain ⟨hi,hb⟩ := w.integrate_lower_sum law periodic hcut ht hη hD boundary
  have link := s.multiplier.links s.h (zero_lt_one.trans_le k.param.nu_large)
  have hcost : 0 ≤ ((lowWords κ N).card : ℝ) * D₂ := mul_nonneg (Nat.cast_nonneg _) hD
  have hpaid := hb.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (w.slab.pos τ ht).le (-(9:ℝ)/10))
      (sq_nonneg (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)))) hcost)
  have localest := s.state
  rw [← sub_sub, sub_mul (_ - V₀)] at localest
  refine ⟨⟨s.h, s.multiplier, s.compress, s.drift, s.matrix, ?_⟩⟩
  refine localest.add_remainder (F := fun z α => -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z))) ?_ hi hpaid
  intro z α
  exact (link z).state_other_eq (s.h z) (w.metric _ (w.here τ ht z)) (hη z) α

end Window
end
end Cusp.StripNorm
