import LowerWord
import LowerShift
import LowerSum
import VolumeRate

/-!
# Summation of the terms carrying a spacing factor

The low order word gains a factor of μ to the power 9/10 on
the square of its next transverse derivative. At length N−1
the resulting derivative has precisely length N.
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
variable {C₁ Ce : ℝ}

theorem j_word_integral (ht : τ ∈ Icc t₀ t₁)
    (hy : ∀ i, y i ≠ t) (hC : 0 ≤ C₁) (hE : 0 ≤ Ce)
    (α : List κ) (ha : α.length < N)
    (he : Integrable (fun z => rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))) ∂m) ≤
        Ce * (μ τ) ^ (-(8:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2) :
    Integrable (fun z => jMajor (μ τ) C₁ (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, jMajor (μ τ) C₁ (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z))) ∂m) ≤
        C₁ * (3 + Ce + (Fintype.card ι : ℝ)) * μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 := by
  obtain ⟨hd,hD⟩ := w.field_mass ht α ha.le
  obtain ⟨hv,hV⟩ := w.shift_mass ht hy α ha
  have h1 : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  exact j_major_integral (w.slab.pos τ ht) h1 hC hE hd he.1 hv hD he.2 hV

theorem j_sum_integral (ht : τ ∈ Icc t₀ t₁)
    (hy : ∀ i, y i ≠ t) (hC : 0 ≤ C₁) (hE : 0 ≤ Ce)
    (he : ∀ α : List κ, α.length ≤ N → Integrable (fun z => rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))) ∂m) ≤
        Ce * (μ τ) ^ (-(8:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2) :
    Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => jMajor (μ τ) C₁ (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z))))) m ∧
    (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => jMajor (μ τ) C₁ (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z)))) ∂m) ≤
        ((lowWords κ N).card : ℝ) * (C₁ * (3 + Ce + (Fintype.card ι : ℝ))) *
          (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2) :=
  low_sum_j d N t (w.slab.pos τ ht) (fun α z => jMajor (μ τ) C₁ (J τ z * ‖mixed e α (q-r) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))))
        (J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z))))
    (fun α ha => w.j_word_integral ht hy hC hE α ha (he α ha.le))

end Window
end
end Cusp.StripNorm
