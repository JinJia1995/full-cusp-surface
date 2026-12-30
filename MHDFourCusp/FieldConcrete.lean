import MHDFourCusp.FieldExamples

/-!
# A single theorem for the pressure bump and both numerical field tests
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

/-- At both displayed fields the appropriate strict order holds throughout
the full compatible perturbation ball, with a uniform positive time gap. -/
theorem formation_explicit (m : ℕ) :
    (∀ d : ℝ, polynomial d = 0 ↔ d = b₀^2) ∧
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    530/10000 < ν ψ q ∧ ν ψ q < 534/10000 ∧
    (0 < deriv (fun b => difference b (strength ψ q)) b₀ ∧
      ν ψ q = -sigma ψ q b₀ / deriv (fun b => difference b (strength ψ q)) b₀) ∧
    ∃ H > (0:ℝ), 2*H ≤ -sigma ψ q b₀ ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      b₀+530/10000*ε ∈ fields ∧ b₀+534/10000*ε ∈ fields ∧
      ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse ψ) ε ρ d (prediction bump b.property) t y x l R G U ∧
      BallWith (Explicit b ε K C H)
        b q ε ρ A K (max m 16) N P ψ d
        (prediction bump b.property) t x l := by
  obtain ⟨poly,lo,hi,_,_,der,H,hH,neg,C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ :=
    formation_field_bump m
  refine ⟨poly,lo,hi,bump_numbers.2.2.1,bump_numbers.2.2.2,der,H,hH,neg,
    C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,get⟩ := all ρ hρ
  obtain ⟨ε₀,hε₀,run⟩ := get (1/50000) (by norm_num)
  refine ⟨A,hA,min ε₀ (1/1000),lt_min hε₀ (by norm_num),?_⟩
  intro ε hε
  obtain ⟨lt,small⟩ := lt_min_iff.mp hε.2
  obtain ⟨f,s⟩ := drift_mem (ε := ε) ⟨hε.1,small⟩
  refine ⟨f,s,?_⟩
  intro b
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε ⟨hε.1,lt⟩ b
  exact ⟨t,y,x,l,R,G,U,plane,ball.improve fun _ _ _ _ _ => explicit_orders hε.1⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation_explicit
