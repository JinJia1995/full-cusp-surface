import LowerUniform
import ProbeCenter
import ProbeControl
import SpacingLines

/-!
# A single central estimate for every admissible slice and every measurable set

First fix the constants in the estimates of the coefficients and the
five commutators. Test the principal rows against all admissible
densities. Only then choose the central set.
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
variable {L₁ Ce Cq W₀ : ℝ}

set_option maxHeartbeats 1800000 in
theorem core_window
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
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
    ∃ L₁ Ce Cq : ℝ, 1 ≤ L₁ ∧ 0 ≤ Ce ∧ 0 ≤ Cq ∧ ∀ τ ∈ Icc t₀ t₁,
      stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ 1 → envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      (∀ z, LowerBounds (b.coeff (q (X τ z))) (S (q (X τ z)))
      ((b.coeff (q (X τ z))).D₀ (fun n => deriv (lineSymm e t a y S q (X τ z) n) 0))
      (lineChange e t a y b q (X τ z)) L₁) ∧
      (∀ α : List κ, α.length ≤ N → Integrable (fun z => rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))) ∂m) ≤
        Ce * (μ τ) ^ (-(8:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2) ∧
      ∀ center : Set Ω, MeasurableSet center →
      (∫ z, coreQ center d N (μ τ) e t a y b q r (X τ) z ∂m) ≤
      Cq * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
        μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2) := by
  obtain ⟨L₁,Ce,hL,hE,hu⟩ := w.lower_uniform (radius := radius) hd hN p hv there hp href hD emb
  obtain ⟨C₀,bg⟩ := w.ref_bound
  have g := w.admissibleSetup hd hN hv there bg hD emb radius
  obtain ⟨R,_,hs⟩ := w.spacing_lines radius hj hw seg
  obtain ⟨C₁,hC,hp₁⟩ := g.probe_control p (fun s => hp s s.property.1) hta hy hs hL
    (fun s => w.q_continuous s.property.1 (hp s s.property.1))
    (fun s z => ⟨_,_,(hu s s.property.1 s.property.2.1 s.property.2.2).1 z⟩)
  obtain ⟨B₁,hB,hr⟩ := w.input_recovery
  refine ⟨L₁,Ce,C₁ * (B₁+1),hL,hE,mul_nonneg hC (add_nonneg hB zero_le_one),?_⟩
  intro τ ht hf hz
  obtain ⟨hb,he⟩ := hu τ ht hf hz
  refine ⟨hb,he,?_⟩
  intro center hcenter
  exact w.q_local ht (hp τ ht) hcenter hB hC (hr τ ht (hp τ ht) center hcenter)
    (hp₁ ⟨τ,ht,hf,hz⟩)
end Window
end
end Cusp.StripNorm
