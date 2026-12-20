import ChartSpacing
import ActualRows

/-!
# A regular window constructed from the graph

On a fixed time slice the spacing is continuous and positive. Compactness
gives a point attaining the minimum, so the minimum is positive too.
No common lower bound on different slices is used.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [MeasurableSpace Ω] {m : Measure Ω} {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {B : Finset (List κ)} {C t₀ t₁ : ℝ}

theorem regular_window (ht : t₀ ≤ t₁) (hN : 8 * sob d ≤ N)
    (hX : Continuous (Function.uncurry X))
    (velocity : ∀ s ∈ Icc t₀ t₁, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hψ : ContDiff ℝ ∞ ψ) (u : UniformTest b S K M H)
    (hχ : Continuous χ) (hcut : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (here : ∀ τ ∈ Icc t₀ t₁, ∀ z, q (X τ z) ∈ K)
    (upper : ∀ τ ∈ Icc t₀ t₁, ∀ z, (q (X τ z)).2.1.1 ≤ 1)
    (hC : 0 ≤ C) (hsp : ∀ β ∈ B, t ∉ β) (hord : ∀ β ∈ B, β.length ≤ sob d)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ γ : List κ, γ.length + sob d ≤ N → ∀ z,
      ‖mixed e γ (join (q-r) (φ-ψ)) (X s z)‖ ≤ C *
        ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e γ (join (q-r) (φ-ψ))) (X s y))) :
    Window m (leastSpacing (graphJ q X)) (graphJ q X) d N e t a y X q r φ ψ b S
      (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H := by
  have p := hp t₀ ⟨le_rfl,ht⟩ (Classical.arbitrary Ω)
  have motion := graph_motion p.graph hX velocity
  have pos (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) : 0 < leastSpacing (graphJ q X) τ := by
    obtain ⟨z,hz⟩ := (motion.least τ hτ).1
    rw [← hz]
    exact (hp τ hτ z).positive
  have lower (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) (z : Ω) :
      leastSpacing (graphJ q X) τ ≤ graphJ q X τ z :=
    (motion.least τ hτ).2 ⟨z,rfl⟩
  refine ⟨⟨hN,p.graph.sub p.ref,p.position.sub hψ,hX,velocity,motion.joint,
    Spacing.continuous_min motion,pos,lower,upper,hC,hsp,hord,emb⟩,
    u,hχ,hcut,p.ref,hnorm,hs,fun _ _ _ => contDiffAt_const,?_,here,fun _ _ _ => rfl,
    fun τ hτ z => (hp τ hτ z).chart⟩
  intro τ hτ z
  norm_num

end Cusp.StripNorm
