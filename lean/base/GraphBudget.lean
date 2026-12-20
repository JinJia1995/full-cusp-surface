import OnGraphMoment
import UniformClosure

/-!
# A signed flux estimate suffices at the top order

The same first derivative bound that is used for the local matrix
controls the derivative of the spacing. Only the nonsingular part of
the energy inequality pays for counting the time derivatives.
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
  {Lv Bf Br : ℝ}
include w

set_option maxHeartbeats 850000 in
theorem graph_budget (k : Costs d N c R ε (testedCost M H))
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ)) (hy : ∀ i, y i ≠ t)
    (hr : ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hψ : ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun w => (r w).2.1.2 i)
    (hL : 0 ≤ Lv) (hv : ValueBound m d N e t X q r b (μ τ) (J τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Lv τ)
    (hf : FineMoment m d N t (μ τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Bf (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))))
    (hg : RoughMoment m d N t (μ τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Br (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))))
    (hB : 0 ≤ Bf) (hC : 0 ≤ Br)
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ z i, ‖directional e i r (X τ z)‖ ≤ B₀)
    (hz : envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius)
    (flux : FluxBudget m d N t (μ τ)
      ((k.A - sumCost ι κ N t P M H Bf Br (yCost ι M Lv)) *
        (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2))
      (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)))) :
    TopRest m d N t (μ τ)
      (k.A * (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2))
      (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))) := by
  obtain ⟨δ,_,hb⟩ := w.test.estimates
  have hi (z : Ω) : (q (X τ z)).2.1.1 ≤ 1 :=
    (w.spacing τ ht z).trans_le (w.slab.upper τ ht z)
  have h1 : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  refine flux.top_rest (a := δ) (w.slab.pos τ ht) h1 (zero_le_one.trans range.derivative.one)
    (zero_le_one.trans w.test.major) (zero_le_one.trans w.test.metric)
    (zero_le_one.trans w.test.one) hB hC (yCost_nonneg ι w.test.major Lv)
    (w.graph_moments ht h hd hN hy hr hψ hL hv hf hg) (fun _ _ _ => rfl)
    (fun _ _ z => (hb _ (w.here τ ht z) (h z).positive.le (hi z)).1)
    (fun _ _ z => w.test.form _ (w.here τ ht z))
    (fun _ _ z => (w.slab.lower τ ht z).trans_eq (w.spacing τ ht z).symm)
    (fun _ _ => hi) ?_ ?_
  · exact fun _ _ z => (range.derivative.at_graph (h z).graph (w.here τ ht z)
      (w.first_size hz ref₁ z) t a y).dJ .t
  · intro _ _ z
    exact pow_le_one₀ (w.range z).1 (w.range z).2

end Window
end
end Cusp.StripNorm
