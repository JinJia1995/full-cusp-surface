import TestedChart
import SplitOrders

/-!
# The two estimates for the physical cutoff energy

The upper bound applies on any slice, in particular on the initial
one. To recover the full strip norm we need the sum of two integrals
over the collars. The two groups of densities may be defined on any
common time interval. Only their values at the time in question enter.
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
variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
    {a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
    {S : Q ι E → LocalEnergy.Form E} {η : T → Ω → ℝ} {M H : ℝ}

theorem Setup.cutoff (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (cs : ContinuousOn S K) (hp : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < S x v v)
    (hs : ∀ x ∈ K, ∀ v w, S x v w = S x w v) :
    ∃ M H : ℝ, 1 ≤ M ∧ 1 ≤ H ∧ ∀ η : T → Ω → ℝ, (∀ s, Continuous (η s)) →
      (∀ s z, η s z ^ 2 * M * H ^ 2 ≤ 1/4) →
      ∀ (s : T) {t₀ t₁ τ : ℝ} {f₁ f₂ : List κ → Spatial.Density Ω t₀ t₁}
        {χ : Ω → ℝ} {μ : ℝ → ℝ}, μ τ = P.μ s → (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) →
        (∀ α : List κ, α.length = N → ∀ z,
          (f₁ α).val τ z = χ z ^ 2 * chartTerm N e X q r φ ψ b S η s α z) →
        (∀ α : List κ, α.length < N → ∀ z,
          (f₂ α).val τ z = χ z ^ 2 * chartTerm N e X q r φ ψ b S η s α z) →
        (Orders.energy m (topWords κ N) (fun α : List κ => Bootstrap.exponent d N (α.count t)) μ f₁ τ +
        Orders.energy m (lowWords κ N) (fun α : List κ => Bootstrap.exponent d α.length (α.count t)) μ f₂ τ ≤ testedCost M H * P.F s ^ 2) ∧
        ∀ {ε : ℝ} {left right : Set Ω}, Continuous χ →
          MeasurableSet left → MeasurableSet right → (∀ z, z ∉ left ∪ right → χ z = 1) →
          (∫ z in left, fullDensity P d N e t X (fun s => q s - r s) (fun s => φ s - ψ s) s z ∂m) +
          (∫ z in right, fullDensity P d N e t X (fun s => q s - r s) (fun s => φ s - ψ s) s z ∂m) ≤ ε ^ 2 →
          Nonempty (Integrated.Comparison m (topWords κ N) (lowWords κ N)
            (fun α : List κ => Bootstrap.exponent d N (α.count t))
            (fun α : List κ => Bootstrap.exponent d α.length (α.count t))
            f₁ f₂ τ (μ τ) (testedCost M H) (P.F s) ε) ∧
          P.F s ^ 2 ≤ testedCost M H * (Orders.energy m (topWords κ N) (fun α : List κ => Bootstrap.exponent d N (α.count t)) μ f₁ τ +
        Orders.energy m (lowWords κ N) (fun α : List κ => Bootstrap.exponent d α.length (α.count t)) μ f₂ τ + ε ^ 2) := by
  obtain ⟨M,H,hM,hH,ht⟩ := h.tested p hc cs hp hs
  refine ⟨M,H,hM,hH,?_⟩
  intro η cη hη s t₀ t₁ τ f₁ f₂ χ μ hμ hχ hf hg
  have h1 := testedCost_one hM hH
  have ht' (α : List κ) (_ : α.length ≤ N) := (ht η cη hη s α).2
  have he := split_orders P d N t s hf hg
  refine ⟨h.energy.cover_upper s h1 hχ ht' he μ hμ,?_⟩
  intro ε left right cχ hL hR hoff hε
  have ho := h.energy.collar s cχ hL hR hoff hε
  have hc' := h.energy.cover s h1 cχ hχ ht' he ho
  rw [← hμ] at hc'
  exact ⟨⟨hc'⟩,Integrated.compare (zero_le_one.trans h1) hc'⟩

end
end Cusp.StripNorm
