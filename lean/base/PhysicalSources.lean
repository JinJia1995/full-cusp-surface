import JointRates
import HighUniform
import PhysicalLow
import GraphFirstSize
import FrozenIdentity

/-!
# Source hypotheses after the coefficient estimates

The choice of local rows is part of the definition of the remainder.
The lower order bound concerns only the other terms in the balance.
The central lengths, the volume estimate and their integrability are
obtained from the graph and its norm.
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

structure PhysicalSources (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε (testedCost M H)) (L jδ τ : ℝ) where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  high : TopRest m d N t (μ τ) (k.A * (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2))
    (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)))
  multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν
  compress : ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀
  drift : ∀ z, DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
    (lines e t a y b q r [] (X τ z)) L
  matrix : ∀ z, ((multiplier.data h).points e t a y b q r (X τ) z).ErrorBounds L H k.δ
  other : OtherSources m d N t (μ τ) (k.A₀ - 2 * L * H) k.G
    (μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    ((k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H) *
      (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)

set_option maxHeartbeats 800000 in
def estimates (ht : τ ∈ Icc t₀ t₁)
    (hr : HighRange b S t a y K (radius + B₀) P CD)
    (hf : k.L = 2 * localCost ι M H P + CD)
    (hD : k.D₀ = LowTest.Point.errorConstant L H)
    (hL : 0 ≤ L) (hj : 0 < jδ) (hc : MeasurableSet center)
    (he : ∀ z, z ∉ center → jδ ≤ J τ z)
    (ref₁ : ∀ z i, ‖directional e i r (X τ z)‖ ≤ B₀)
    (hz : envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius)
    (s : PhysicalSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ τ) :
    Estimates m center μ (stripSize m μ J d N e t X (q - r) (φ - ψ))
      e t a y X q r φ ψ b S η χ l U A U₀ f k τ where
  h := s.h
  L := localRows e t a y b q r (X τ)
  CB := localCost ι M H P
  CD := CD
  fixed := hf
  high := hr.budget w.test s.h (w.here τ ht)
    (fun z => (w.spacing τ ht z).trans_le (w.slab.upper τ ht z))
    (w.first_size hz ref₁) s.high
  multiplier := s.multiplier
  low := w.physical_low ht s.h s.multiplier hc hL hj hD he s.compress s.drift s.matrix s.other

end Window
end
end Cusp.StripNorm
