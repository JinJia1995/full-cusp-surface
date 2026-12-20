import FullCuspOutcome

/-!
# Formation of the full incoming cusp surface in three space dimensions

The two angular variables have period 2π. The initial datum and its weak
derivatives are specified on the original spatial cylinder. There is no
assumption on the coincidence set of the first contacts. In particular
the time function can be constant on the entire torus.

The statement with a prescribed amplitude functional comes first.
The second statement has only the symmetric system and plane profile
as hypotheses. The conclusions in Formation all concern the same U, T
and Z. Fiber and Tube record the trace and the physical blow-up laws.
-/
namespace Cusp.Branch
open Set FullClock FullAtlas FullBoundary SimpleWave Cartesian
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

/-- The time window, amplitude radius, compact state set, speed bound
and all smallness thresholds are chosen before the perturbation. -/
def FullCuspTheorem (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Prop :=
  ∃ σ r : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ 0 < r ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
    ∃ (H : Set E) (ν η C : ℝ), IsCompact H ∧ H ⊆ Ω ∧ 1 ≤ ν ∧ 0 < η ∧ 0 < C ∧
      SpeedBound (problem A D Ω 0) B H ν ∧
      ∀ J : Init E, WeakPerturbation N per center radius J →
        size N center radius J ≤ η →
        ∃ (U : Space 2 → E) (T : Y 2 → ℝ) (Z : Chart U T),
          Z.R = r ∧ Z.d = τ/8 ∧
          Formation A D Ω f w x₀ ℓ J H ν C (size N center radius J) Z

theorem Symmetric.full_cusp_with_amplitude (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    FullCuspTheorem A D B Ω f w x₀ ℓ := by
  obtain ⟨g,σ,hσ,ht,shape,run⟩ := full_family sys prof ℓ unit
  refine ⟨σ,g.win.r,hσ,ht,g.win.radius,?_⟩
  intro τ hτ hs
  have hT := hs.trans_lt ht
  have tight := hs.trans shape
  obtain ⟨N₀,order⟩ := run τ hτ hs
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨b,K,ν,L,η,hK,hn,_,hη,speed,start⟩ := order N hN center radius
  obtain ⟨C,hC,bound⟩ := b.contact_bound hτ hT tight
  refine ⟨b.K,ν,η,C,b.compact,b.inside,hn,hη,hC,speed,?_⟩
  intro J orig norm
  obtain ⟨s⟩ := start J orig norm
  exact ⟨_,_,Cuts.chart s.covered,s.matchData.rad,s.matchData.depth,
    s.formation sys hτ hT tight orig hK hn speed
      (bound s.positive s.matchData s.narrow s.small orig s.covered)⟩

/-- The full surface theorem with the native three-dimensional solver. -/
theorem Symmetric.strong_order_native3_full_cusp
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv f x₀) = 1 ∧ FullCuspTheorem A D B Ω f w x₀ ℓ := by
  obtain ⟨ℓ,unit⟩ := functional prof.tangent
  exact ⟨ℓ,unit,sys.full_cusp_with_amplitude prof ℓ unit⟩

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.full_cusp_with_amplitude
#print axioms Cusp.Branch.Symmetric.strong_order_native3_full_cusp
