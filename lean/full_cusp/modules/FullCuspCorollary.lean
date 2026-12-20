import FullCuspMain

/-!
# A formulation in terms of the physical singularities

This corollary of the complete result suppresses all clocks. It
identifies exactly which points of each terminal line are in the
classical development of the original weak datum. The solution,
its graph and the maximal development belong to the same problem.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullAtlas FullBoundary SimpleWave Branch
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ} {J : Init E} {U : Space 2 → E} {R : Y 2 → ℝ} {Z : Chart U R}

/-- The regular portion of the terminal graph belongs to the development.
The contact itself is excluded even if it occurs later than the first
singular time on the cylinder. -/
theorem WeakMaximalBoundary.membership (maximal : WeakMaximalBoundary A D B Ω f J Z)
    (positive : ∀ y, 0 < R y) (x : ℝ) (y : Y 2) :
    event (R y) x y ∈ weakUnion A D B Ω f J ↔ x ≠ Z.location y := by
  obtain ⟨d,_,union,inc,_,boundary,_⟩ := maximal
  rw [← union]
  constructor
  · rintro live rfl
    have bd : Z.contact y ∈ frontier d.dom ∩ roof R := by
      rw [boundary]
      exact mem_range_self y
    exact bd.1.2 (mem_interior_iff_mem_nhds.mpr
      (d.nhds_of_pos live (by simpa only [Chart.contact,time_event] using positive y)))
  · intro different
    apply Classical.byContradiction
    intro out
    have roofpt : event (R y) x y ∈ roof R := by simp [roof]
    have bd : event (R y) x y ∈ frontier d.dom ∩ roof R :=
      ⟨⟨closure_mono inc (roof_closure_below positive roofpt),fun h => out (interior_subset h)⟩,
        roofpt⟩
    rw [boundary] at bd
    obtain ⟨z,hz⟩ := bd
    have eq : z = y := by simpa [Chart.contact] using congrArg transverse hz
    subst z
    exact different (by simpa [Chart.contact] using congrArg (Cartesian.longitudinal 2) hz.symm)

end
end Cusp.FullClock

namespace Cusp.Branch
open Set FullClock FullAtlas FullAtlas.Cuts FullBoundary SimpleWave Cartesian
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

/-- A physical version without construction data or choices of clocks.
For the graph derivatives and the full rescaled differential see
Symmetric.complete_cusp_with_amplitude and FullClock.Surface. -/
theorem Symmetric.physical_cusp_surface (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
    ∃ (H : Set E) (η r ν : ℝ) (c : Constants), IsCompact H ∧ H ⊆ Ω ∧
      0 < η ∧ 0 < r ∧ 0 < ν ∧
      ∀ J : Init E, WeakPerturbation N per center radius J → size N center radius J ≤ η →
      ∃ (U : Space 2 → E) (R : Y 2 → ℝ) (Z : Chart U R),
        Formation A D Ω f w x₀ ℓ J H ν c.surface (size N center radius J) Z ∧
        SurfaceBound w x₀ Z (c.surface * size N center radius J) ∧
        Profiles Z r c.duration c.radius c.lower c.upper c.lip c.remainder ∧
        (∀ y, Z.ContactRank A D y) ∧ FirstSlice Z ∧ WeakMaximalBoundary A D B Ω f J Z ∧
        ∀ x y, event (R y) x y ∈ weakUnion A D B Ω f J ↔ x ≠ Z.location y := by
  obtain ⟨g,σ,hσ,_,_,run⟩ := sys.complete_cusp_with_amplitude prof ℓ unit
  obtain ⟨N₀,solve⟩ := run σ hσ le_rfl
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨b,W,K,ν,C,η,c,R,ρ,window,choices,_,solveJ⟩ := solve N hN center radius
  refine ⟨b.K,η,g.win.r/2,8*ν,c,b.compact,b.inside,choices.threshold,
    half_pos g.win.radius,by linarith only [choices.speed],?_⟩
  intro J data small
  obtain ⟨s,surface⟩ := solveJ J data small
  have result := surface.estimates.detailed
  exact ⟨_,_,chart s.covered,result.formation,result.top,result.profiles,result.rank,surface.first,
    surface.weak,surface.weak.membership result.formation.solution.positive⟩

end
end Cusp.Branch

#print axioms Cusp.FullClock.WeakMaximalBoundary.membership
#print axioms Cusp.Branch.Symmetric.physical_cusp_surface
