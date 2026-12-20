import VolumeRate
import AllRows
import GeoGraphBound
import ReferenceCompact
import UniformValue

/-!
# Uniform integral estimate for the geometric and value equations

The coefficient is fixed on all admissible slices before summing
over either range of orders. We keep the divergence on the left
so that neither estimate needs one additional spatial derivative.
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

set_option maxHeartbeats 1200000 in
theorem uniform_volume
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (href : ∀ τ ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ τ ∈ Ico t₀ t₁,
      stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      ∀ α : List κ, α.length ≤ N →
      Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, |χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))| ∂m) ≤ V * (μ τ)^(-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 := by
  obtain ⟨C₀,bg⟩ := w.ref_bound
  have g := w.admissibleSetup hd hN hv there bg hD emb radius
  have hb := w.reference_compact p there radius
  obtain ⟨Ce,hE,he⟩ := g.all_rows p (fun s => hp s s.property.1) hb
    (fun s => href s s.property.1)
  obtain ⟨Lv,_,hval⟩ := w.uniform_value hd hN p.compact hv p.domain p.inside
    p.smooth there bg hD emb radius
  obtain ⟨R,hR,hcoef⟩ := w.uniform_geo radius p hta hj hw seg
  refine ⟨_,volumeFactor_nonneg (zero_le_one.trans w.test.one) hR
    (geoSourceCost_nonneg ι M H) Lv hE,?_⟩
  intro τ ht hf hz α ha
  have ht' : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le⟩
  have hψ := (href τ ht' (Classical.arbitrary Ω)).smooth
  exact w.graph_volume_rate ht' (hp τ ht') hψ (fun z => (href τ ht' z).eq) hR α ha
    (hval τ ht' hf hz α ha) (he α ha ⟨τ,ht',hf,hz⟩) (hcoef τ ht hf hz α)

end Window
end
end Cusp.StripNorm
