import MHDFourCusp.FieldFormation
import MHDFourCusp.FieldRefine
import MHDFourCusp.FieldTransition

/-!
# Magnetic-field transition for the four actual incoming cusp surfaces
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

/-- Uniform in b, including fields depending on ε. The numbers K and C are
chosen before the perturbations, the state radius and the amplitude. -/
theorem formation_transition (m : ℕ) (h : Shape V q) :
    (0 < deriv (fun b => difference b (strength V q)) b₀ ∧
      ν V q = -sigma V q b₀ / deriv (fun b => difference b (strength V q)) b₀) ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse V) ε ρ d (prediction h b.property) t y x l R G U ∧
      BallWith (Transition V q b ε K C) b q ε ρ A K (max m 16) N P V d (prediction h b.property) t x l := by
  obtain ⟨L,hL,bound⟩ := h.displacement_bound
  obtain ⟨d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation m h
  have hm := h.amplitude
  have hC : 0 < 4*(16*strength V q*K+L*|ν V q|) := by positivity
  refine ⟨h.first_correction,_,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,get⟩ := all ρ hρ
  refine ⟨A,hA,min ε₀ (1/4/L),lt_min hε₀ (by positivity),?_⟩
  intro ε he b
  obtain ⟨small,size⟩ := lt_min_iff.mp he.2
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := get ε ⟨he.1,small⟩ b
  refine ⟨t,y,x,l,R,G,U,plane,ball.strengthen ?_⟩
  intro T t₀ per reg g low
  refine transition hm he.1 hC per reg ?_ low
  intro i j hi hj w z
  exact h.pair b.property he.1 hK hL ((lt_div_iff₀ hL).mp size).le
    (bound b b.property) hi hj (g i j hi hj w z)

/-- The same conclusion for the explicit pressure bump, including a
rational enclosure and uniqueness of the leading critical field. -/
theorem transition_bump (m : ℕ) :
    (∀ d : ℝ, polynomial d = 0 ↔ d = b₀^2) ∧
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    (0 < deriv (fun b => difference b (strength Bump.ψ Bump.q)) b₀ ∧
      ν Bump.ψ Bump.q = -sigma Bump.ψ Bump.q b₀ / deriv (fun b => difference b (strength Bump.ψ Bump.q)) b₀) ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse Bump.ψ) ε ρ d (prediction bump b.property) t y x l R G U ∧
      BallWith (Transition Bump.ψ Bump.q b ε K C) b Bump.q ε ρ A K (max m 16) N P Bump.ψ d (prediction bump b.property) t x l :=
  ⟨fun d => by rw [critical_sq, root_iff],critical_bounds.1,critical_bounds.2,
    formation_transition m bump⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation_transition
#print axioms MHDFourCusp.MHD.General.SingleBump.transition_bump
