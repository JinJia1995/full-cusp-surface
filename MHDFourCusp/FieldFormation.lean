import MHDFourCusp.FieldUniform

/-!
# The fixed even pressure bump over the full range of longitudinal fields
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
variable {V : ℝ → ℝ} {q : ℝ}

/-- Arbitrary fixed shape, all fields, all four surfaces and the full
compatible ball. Both orders of the scaled gap are in BranchGaps. -/
theorem formation (m : ℕ) (h : Shape V q) :
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse V) ε ρ d (prediction h b.property) t y x l R G U ∧
      Ball b q ε ρ A K (max m 16) N P V d (prediction h b.property) t x l := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨D,_,hs⟩ := support_radius h.plane
  refine formation_compact m (b := (Subtype.val : ↥fields → ℝ))
    (q := fun _ => q) (V := fun _ => V)
    (fun b => b.property) continuous_subtype_val (fun _ => h) ?_ (fun _ => hs)
  intro n
  exact continuous_const (y := jet (φ := fun _ : Unit => pulse V) (fun _ => h.plane) n ())

/-- The explicit profile exp(-1/(1-x²)) on (-1,1) and zero outside.
The characteristic order can change only near the unique field b₀. -/
theorem formation_bump (m : ℕ) :
    (∀ d : ℝ, polynomial d = 0 ↔ d = b₀^2) ∧
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse Bump.ψ) ε ρ d (prediction bump b.property) t y x l R G U ∧
      Ball b Bump.q ε ρ A K (max m 16) N P Bump.ψ d (prediction bump b.property) t x l :=
  ⟨fun d => by rw [critical_sq, root_iff],critical_bounds.1,critical_bounds.2,formation m bump⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation
#print axioms MHDFourCusp.MHD.General.SingleBump.formation_bump
