import PhysicalDensity

/-!
# Separation of the state flux from the other squares

The same time line is used for the full density and for its state part.
Agreement of the state flux as a germ is enough. There is no separate
assumption on its contribution to the derivative of the density.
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
open Column Geometric

def baseSquare (e : κ → D) (q r : D → Q ι E) (φ ψ : D → ℝ)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (α : List κ) (x : D) : ℝ :=
  let u := mixed e α (q-r) x
  let c := b.coeff (q x)
  (‖u.1‖^2 + mixed e α (φ-ψ) x ^ 2) +
    testedPair (S (q x)) (Gₐ c (column u)) (Gₐ c (column u)) (Gᵢ c (column u))

theorem baseSquare_nonneg (e : κ → D) (q r : D → Q ι E) (φ ψ : D → ℝ)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (α : List κ) (x : D)
    (hp : ∀ v, 0 ≤ S (q x) v v) :
    0 ≤ baseSquare e q r φ ψ b S α x :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (testedPair_nonneg _ hp (hp _))

theorem derivative_parts {f g h : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (he : ∀ᶠ s in 𝓝 0, f s = h s + g s) :
    deriv f 0 = deriv g 0 + deriv h 0 := by
  have eq : h =ᶠ[𝓝 0] (fun s => f s - g s) := he.mono fun _ e => (eq_sub_of_add_eq e.symm)
  rw [eq.deriv_eq, deriv_sub hf hg]
  ring

theorem ChartPatch.parts (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (N : ℕ) (α : List κ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g 0)
    (he : ∀ᶠ s in 𝓝 0, chartSquare N e q r φ ψ b S η α (FromGraph.line (X τ z) (e t) s) =
      baseSquare e q r φ ψ b S α (FromGraph.line (X τ z) (e t) s) + g s) :
    (w.word N α).val τ z = χ z ^ 2 * g 0 + χ z ^ 2 * baseSquare e q r φ ψ b S α (X τ z) ∧
    (w.word N α).rate τ z = χ z ^ 2 * deriv g 0 + χ z ^ 2 *
      deriv (baseSquare e q r φ ψ b S α ∘ FromGraph.line (X τ z) (e t)) 0 := by
  have hd : DifferentiableAt ℝ (chartSquare N e q r φ ψ b S η α ∘ FromGraph.line (X τ z) (e t)) 0 :=
    (FromGraph.along e t ((w.smooth N α τ ht z).differentiableAt
      (by norm_num))).differentiableAt
  have hv := he.self_of_nhds
  simp only [FromGraph.line, zero_smul, add_zero] at hv
  constructor
  · rw [w.value N α ht z, hv, mul_add, add_comm]
  · rw [w.on_line N α ht z, derivative_parts (h := baseSquare e q r φ ψ b S α ∘
      FromGraph.line (X τ z) (e t)) hd hg he, mul_add]

end
end Cusp.StripNorm
