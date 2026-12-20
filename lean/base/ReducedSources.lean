import PairClosure
import LowVolume
import VolumeSum
import UpperIntegral

/-!
# Removing the upper integral hypothesis

The upper estimate follows from the graph equations and the collar bound.
In the lower estimate the same volume terms use part of the coefficient B.
The lower state fluxes and their multiplier are kept together.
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

structure StateData (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε (testedCost M H)) (L jδ V₀ τ : ℝ) where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν
  compress : ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀
  drift : ∀ z, DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
    (lines e t a y b q r [] (X τ z)) L
  matrix : ∀ z, ((multiplier.data h).points e t a y b q r (X τ) z).ErrorBounds L H k.δ
  state : StateSources m d N t (μ τ) (k.A₀ - 2 * L * H) k.G
    (μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    ((k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H - V₀) *
      (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))
      (fun z => stateOther e t a y b q r S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {cut : Ω → ℝ} {face : ι → Ω → Ω → Prop} {V D₁ A₁ : ℝ}
include w

set_option maxHeartbeats 1200000 in
theorem restore_sources (k : Costs d N c R ε (testedCost M H))
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁)
    (hcut : Continuous cut) (ht : τ ∈ Icc t₀ t₁)
    (hV : 0 ≤ V) (hD : 0 ≤ D₁)
    (cost : A₁ + ((topWords κ N).card : ℝ) * (V + D₁) ≤ k.A)
    (vol : ∀ α : List κ, α.length ≤ N →
      Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, |χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))| ∂m) ≤ V * (μ τ)^(-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    (boundary : ∀ α : List κ, α.length = N →
      (∫ z, cut z * (chartFlux e q r b S α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₁ * ε ^ 2)
    (hs : Nonempty (StateData m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ (((lowWords κ N).card : ℝ) * V) τ)) :
    Nonempty (GraphSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ A₁ τ) := by
  obtain ⟨s⟩ := hs
  have hp := w.slab.pos τ ht
  have hu := w.top_integral law periodic hcut ht s.h hV hD vol boundary
  have hfac : 0 ≤ (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (sq_nonneg _)) (sq_nonneg _)
  have hv : 0 ≤ ((lowWords κ N).card : ℝ) * V := mul_nonneg (Nat.cast_nonneg _) hV
  have hc : ((topWords κ N).card : ℝ) * (V + D₁) ≤ k.A - A₁ :=
    le_sub_iff_add_le'.mpr cost
  obtain ⟨hi,hb⟩ := low_sum_volume d N t hp (F := stripSize m μ J d N e t X (q - r) (φ - ψ) τ)
    (fun α z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) vol
  rw [← mul_assoc] at hb
  exact ⟨⟨s.h, hu.trans (mul_le_mul_of_nonneg_right hc hfac),
    s.multiplier, s.compress, s.drift, s.matrix,
    w.low_volume_cost ht s.h ((s.multiplier.data s.h).points e t a y b q r (X τ))
      (fun _ => rfl) hv s.state hi hb⟩⟩

end Window
end
end Cusp.StripNorm
