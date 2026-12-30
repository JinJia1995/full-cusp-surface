import MHDFourCusp.PhysicalTrace
import MHDFourCusp.RegularMixed

/-!
# Uniform restart bounds on regular subgraphs

Choose the amplitude first and then the positive lower bound m, which
may depend on the amplitude. Neither the regular subgraph nor the graph
at which the equation is to be restarted enters the constant. Only the
late principal strip at the point of evaluation requires a lower bound.
-/

set_option autoImplicit false
namespace MHDFourCusp.Regional
open Set Filter Topology MHD
open PlaneRays (α X)
open PlaneFlow (Below Point)
open scoped ContDiff
noncomputable section

variable {K : Set State} {B m M L δ A τ : ℝ} {p : ℕ}

/-- Full Fréchet derivatives in physical spacetime. This also gives one
more derivative of the state than the prescribed wave order. -/
theorem spacetime_bounds (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique)
    (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T U p τ A L ε, Estimates T U K N p τ A L ε B →
      ∀ z, Below T z →
        (τ ≤ z.1 → ∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z) →
        ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ C := by
  obtain ⟨C,hC,hc'⟩ := Physical.at_point N hc ho hB hm
  refine ⟨C,hC,?_⟩
  intro T U p τ A L ε h z hz hl
  refine hc' T U 1 z p A ε h.bg hz h.pos.le h.small ?_
  exact (le_total z.1 τ).imp (h.early z hz) (fun ht => ⟨h.late z hz ht,hl ht⟩)

/-- Bounds for a graph trace through order N+1. The estimate is
pointwise in x, so it can also be used on a single raised plateau. -/
theorem restart_bounds (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique)
    (hB : 0 ≤ B) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T U p τ A L ε, Estimates T U K N p τ A L ε B →
      ∀ R : ℝ → ℝ, ContDiff ℝ ∞ R → ∀ x, Below T (R x,x) →
        (τ ≤ R x → ∀ i, |α U i (R x,x)| ≤ A → m ≤ Bootstrap.J (X U) (α U) i (R x,x)) →
        (∀ k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedDeriv k R x‖ ≤ M) →
        ∀ k ≤ N+1, ‖iteratedDeriv k (fun y => U (R y,y)) x‖ ≤ C := by
  obtain ⟨C,hC,hc'⟩ := spacetime_bounds N hc ho hB hm
  refine ⟨Physical.traceCost M C (N+1),Physical.traceCost_nonneg hM hC _,?_⟩
  intro T U p τ A L ε h R hr x hz hl hd
  exact Physical.trace_bounds hr (h.bg.smooth _ hz) hM hC hd (hc' _ _ _ _ _ _ _ h _ hz hl)

/-- The regular-side estimates are supplied by the initial Cauchy problem.
The lower bound m, the graph height bound M on its derivatives and the
resulting constant are allowed to depend on ε. -/
theorem restart_from_data (N : ℕ) (hp : 2 ≤ p) (hl : 0 ≤ L)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (ha : Entry.radius δ p < A) (ht : 2*A < δ*τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ m M : ℝ, 0 < m → 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ T U, Regular T U ε → (∀ x, T x ≤ L/ε) →
        (∀ z, Below T z →
          (τ ≤ z.1 → ∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z) →
          ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ C) ∧
        (∀ R : ℝ → ℝ, ContDiff ℝ ∞ R → ∀ x, Below T (R x,x) →
          (τ ≤ R x → ∀ i, |α U i (R x,x)| ≤ A → m ≤ Bootstrap.J (X U) (α U) i (R x,x)) →
          (∀ k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedDeriv k R x‖ ≤ M) →
          ∀ k ≤ N+1, ‖iteratedDeriv k (fun y => U (R y,y)) x‖ ≤ C) := by
  obtain ⟨K,hc,ho,_,B,hB,he⟩ := estimates N hp hl hd hd' ha ht
  filter_upwards [he] with ε hε
  intro m M hm hM
  obtain ⟨C,hC,h₁⟩ := spacetime_bounds N hc ho hB.le hm
  obtain ⟨D,hD,h₂⟩ := restart_bounds N hc ho hB.le hm hM
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro T U h hT
  have h₀ := hε T U h hT
  exact ⟨fun z hz hh k hk => (h₁ _ _ _ _ _ _ _ h₀ z hz hh k hk).trans (le_add_of_nonneg_right hD),
    fun R hr x hz hh hb k hk => (h₂ _ _ _ _ _ _ _ h₀ R hr x hz hh hb k hk).trans
      (le_add_of_nonneg_left hC)⟩

end
end MHDFourCusp.Regional
