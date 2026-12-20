import FullBound
import ZBounds
import ValuePair

/-!
# The extra transverse derivative and the value pairings

The fields in the two inequalities are evaluated on the same graph.
Only first derivatives of the undifferentiated coefficients are needed
to pass from a state column to its transverse derivative.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {α : List κ}
  [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
variable {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}

theorem Energy.transverse (h : Energy m P d N e t X u f) :
    ZLoss.Energy m P d N e t X u := by
  refine ⟨fun _ hn => h.state_control hn, ?_⟩
  intro β hn
  exact of_size (fun s => (h.continuous β s).snd.fst.snd) zero_le_one
    (fun s => by rw [one_mul]; exact h.slopes β hn s)

variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
    {a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

omit [FiniteDimensional ℝ E] in
/-- No coefficient bound for the differentiated column is assumed.
The result includes the case of a word of length N - 1. -/
theorem Setup.extra_derivative (h : Setup m P d N e t X q r f K B L C D₀)
    (p : NormalRows.Region b K U) (j : κ) (hj : j ≠ t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length < N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (fun z => directional e j
          (ZLoss.Z e α (b.coeff ∘ q s) (q s - r s)) (X s z)) ≤
        R * (P.μ s ^ (-9/10 : ℝ) * P.F s) := by
  obtain ⟨M,hM⟩ := ZLoss.bounds b j p.compact (fun z hz => p.smooth z (p.inside hz))
    h.field h.here (le_max_left 0 (L+C))
    (fun s z => (h.gradient j s z).trans (le_max_right _ _))
  exact h.energy.transverse.loss_all hM h.energy.field h.energy.chart hj

theorem Setup.value_pair (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s))
    (hr : ∀ s z, ValueRate.Equations e t b (r s) (ψ s) (X s z))
    (A₀ : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      let v := ValuePair.column e α (q s) (r s) (φ s) (ψ s)
      Integrable (fun z => A₀ (v (X s z)) (directional e t v (X s z))) m ∧
      Slice.weight P d α.length (α.count t) s ^ 2 *
        (∫ z, |A₀ (v (X s z)) (directional e t v (X s z))| ∂m) ≤
        R * P.μ s ^ (-1/2 : ℝ) * P.F s ^ 2 :=
  ValuePair.from_evolution h.energy (h.data p.compact) p.domain p.inside p.smooth hφ hψ
    (fun s z => (p.evolution_on_slice (h.data p.compact) h.spacing hφ hc s z).self_of_nhds)
    hr A₀

end
end Cusp.StripNorm
