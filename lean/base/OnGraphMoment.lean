import TopMass
import YMoment
import FluxBudget
import GraphFirstSize

/-!
# The four integrals on a graph slice

A word with no time letter needs no gain. In the other case the time
derivative in each transverse column can be placed on a value equation.
The same graph spacing is used for that estimate and for the energy.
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

def ValueBound (m : Measure Ω) (d N : ℕ) (e : κ → D) (t : κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (b : Normal.Symbols ι E) (ρ : ℝ) (J : Ω → ℝ) (F Lv τ : ℝ) : Prop :=
  ∀ β : List κ, β.length = N → Exchange.weight ρ (s₀ d) t β * Exchange.size m J
    (fun z => mixed e β ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)) ≤ Lv * F

def FineMoment (m : Measure Ω) (d N : ℕ) (t : κ) (ρ F Bf : ℝ)
    (u : List κ → Ω → TopTest.Jet ι E) : Prop :=
  ∀ α : List κ, α.length = N → Integrable (fun z => (u α z).fineRows) m ∧
    Exchange.weight ρ (s₀ d) t α ^ 2 * (∫ z, (u α z).fineRows ∂m) ≤
      Bf * ρ ^ (-(3:ℝ)/5) * F^2

def RoughMoment (m : Measure Ω) (d N : ℕ) (t : κ) (ρ F Br : ℝ)
    (u : List κ → Ω → TopTest.Jet ι E) : Prop :=
  ∀ α : List κ, α.length = N → Integrable (fun z => (u α z).roughRows) m ∧
    Exchange.weight ρ (s₀ d) t α ^ 2 * (∫ z, (u α z).roughRows ∂m) ≤
      Br * ρ ^ (-(8:ℝ)/5) * F^2

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

set_option maxHeartbeats 700000 in
theorem graph_moments
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ)) (hy : ∀ i, y i ≠ t)
    (hr : ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hψ : ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun w => (r w).2.1.2 i)
    (hL : 0 ≤ Lv) (hv : ValueBound m d N e t X q r b (μ τ) (J τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Lv τ)
    (hf : FineMoment m d N t (μ τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Bf (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))))
    (hg : RoughMoment m d N t (μ τ) (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Br (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)))) (α : List κ) (ha : α.length = N) :
    TopTest.Moments m (μ τ) (Exchange.weight (μ τ) (s₀ d) t α ^ 2)
      (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) (testedCost M H) Bf Br
        (yCost ι M Lv) (α.count t) (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)) α) := by
  let J' := fun z => (q (X τ z)).2.1.1
  have he : J' = J τ := funext (w.spacing τ ht)
  have cx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have cj : Continuous J' := (w.graph.continuous.comp cx).snd.fst.fst
  have hs := w.top_mass ht h α ha (localRows e t a y b q r (X τ) α)
  refine ⟨hs.1, (hf α ha).1, (hg α ha).1, y_integrable m cx cj h α,
    hs.2, (hf α ha).2, (hg α ha).2, ?_⟩
  intro hp
  have hpos : ContDiff ℝ ∞ ψ := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    simpa only [Pi.sub_apply, sub_sub_cancel] using (h z).position.sub w.slab.position
  obtain ⟨δ,_,hb⟩ := w.test.estimates
  have hV (z : Ω) := (hb _ (w.here τ ht z) (h z).positive.le
    ((w.spacing τ ht z).trans_le (w.slab.upper τ ht z))).1.slope
  have hv' : ValueBound m d N e t X q r b (μ τ) J' (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) Lv τ := he.symm ▸ hv
  exact (y_moment m cx cj (fun z => (h z).positive) h hr hpos hψ (w.slab.pos τ ht)
    hd hN hy w.test.major hV hL (stripSize_nonneg _ _ _ _ _ _ _ _ _ _ _) hv'
    ha (List.count_pos_iff.mp hp)).2

end Window
end
end Cusp.StripNorm
