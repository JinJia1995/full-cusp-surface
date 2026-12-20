import IntegralBudget
import UniformPair

/-!
# Reduction to a signed integral in graph coordinates

The upper estimate has a single integral hypothesis. It contains the
derivative of the value and geometry energy and the spatial divergence
of the state fluxes. All state source pairings have been estimated.
The lower order hypotheses retain their earlier form.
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

structure GraphSources (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε (testedCost M H)) (L jδ A₁ τ : ℝ) where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  high : Orders.weighted (topWords κ N) (topPower d N t) (μ τ)
      (fun α => ∫ z, χ z ^ 2 * chartRemainder e t a y q r φ ψ b S α (X τ z) ∂m) ≤
        (k.A - A₁) * (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2)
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

variable [FiniteDimensional ℝ E] {D₀ width : ℝ}
namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

set_option maxHeartbeats 850000 in
theorem reduce_to_graph
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hr : ∀ τ ∈ Icc t₀ t₁, ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ t₁, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z'))
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ {c R ε : ℝ} (k : Costs d N c R ε (testedCost M H)),
      ∀ τ ∈ Ico t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      Nonempty (GraphSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ A₁ τ) →
      Nonempty (PhysicalSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ τ) := by
  obtain ⟨A₁,hA,hu⟩ := w.uniform_pairs hd hN p hv hradius there hta hy hp hr hψ hD emb hj hw seg range ref₁
  refine ⟨A₁,hA,?_⟩
  rintro c R ε k τ ht hF henv ⟨s⟩
  have hi := w.integral_budget ⟨ht.1,ht.2.le⟩ s.h s.high
  exact ⟨⟨s.h, hu k τ ht hF henv s.h hi,
    s.multiplier, s.compress, s.drift, s.matrix, s.other⟩⟩

end Window
end
end Cusp.StripNorm
