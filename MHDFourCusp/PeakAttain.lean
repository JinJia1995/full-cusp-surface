import MHDFourCusp.PeakScaling

/-!
# Realization of each of the ten orders with a fixed quadratic-scale velocity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice Expansion)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

theorem formation_ten (m : ℕ) : Nat.card {r : Rank // Ten r} = 10 ∧
    ∀ r : Rank, Ten r →
    ∃ U : ℝ → ℝ, Local U ∧ SmoothFamily (fun t : Icc (0:ℝ) 1 => t.val • U) (9/10) ∧
    (∀ η > (0:ℝ), ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e, Small 2 (η*Real.sqrt ε) (ε • U)) ∧
    ∃ c > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) ε₀,
      (∀ x, ε * (ε • U) x = ε^2*U x) ∧
      Result (max m 16) N L A ρ ε (ε • U) (Ranked r c) := by
  refine ⟨ten_count,?_⟩
  intro r hr
  obtain ⟨d,bal,p⟩ := hr.examples
  have strict : Prescribed.Strict r d := by
    intro i j lt
    exact p _ _ (by simpa only [r.apply_symm_apply] using lt)
  obtain ⟨V,U,_,hu,z,D,K,_,ρ₀,hρ,N₀,hN,go⟩ := formation_offsets m d
  refine ⟨U,hu,hu.scaled,hu.below,_,half_pos strict.delta_pos,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,min e 1,⟨lt_min he one_pos,min_le_right _ _⟩,?_⟩
  intro ε hε
  have a := (run ε ⟨hε.1,(lt_min_iff.mp hε.2).1⟩).2
  have eq : path V U (Real.sqrt ε) = ε • U := by
    ext x
    simp [path,z bal,Real.sq_sqrt hε.1.le]
  rw [eq] at a
  refine ⟨fun x => by rw [Pi.smul_apply,smul_eq_mul,sq,mul_assoc],?_⟩
  apply a.add
  intro T _ _ h i j lt
  obtain ⟨y,w,b,c,g⟩ := h.2 i j (p _ _ lt)
  exact ⟨y,w,b,c,by linarith only [g,strict.gap lt]⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.formation_ten
