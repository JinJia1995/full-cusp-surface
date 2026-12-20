import GraphBudget
import UniformRows
import ReferenceCompact
import SpacingLines

/-!
# A common constant for the state terms in the upper estimate

Take all slices on which the two temporary bounds hold. The common
constant is fixed on this set before selecting the coefficients in
the comparison argument or the endpoint of a shorter interval.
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
variable [FiniteDimensional ℝ E] {D₀ width : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

set_option maxHeartbeats 1100000 in
theorem uniform_pairs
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
      ∀ (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)),
      FluxBudget m d N t (μ τ) ((k.A - A₁) * (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2))
        (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))) →
      TopRest m d N t (μ τ) (k.A * (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2))
        (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))) := by
  obtain ⟨C₀,bg⟩ := w.ref_bound
  have g := w.admissibleSetup hd hN hv there bg hD emb radius
  obtain ⟨Rj,_,hJ⟩ := w.spacing_lines radius hj hw seg
  have hb := w.reference_compact p there radius
  obtain ⟨Lv,Bf,Br,hL,hB,hC,hu⟩ := g.commuted_moments p
    (fun s => hp s s.property.1) hta hy hradius hJ hb (fun _ => χ)
  have hcost := sumCost_nonneg ι κ N t (zero_le_one.trans range.derivative.one)
    (zero_le_one.trans w.test.major) (zero_le_one.trans w.test.metric)
    (zero_le_one.trans w.test.one) hB hC (yCost_nonneg ι w.test.major Lv)
  refine ⟨_,hcost,?_⟩
  intro c R ε k τ ht hF henv h hflux
  have hτ : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le⟩
  obtain ⟨hval,hf,hg⟩ := hu ⟨τ,hτ,hF,henv⟩
  exact w.graph_budget k hτ h hd hN hy (hr τ hτ) (hψ τ hτ) hL
    (fun β hβ => hval β hβ.le) hf hg hB hC range (ref₁ τ ht) henv hflux

end Window
end
end Cusp.StripNorm
