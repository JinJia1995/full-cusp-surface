import MHDFourCusp.FieldBall

/-!
# Sharpen the comparison on the same classical development
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
variable {V : ℝ → ℝ} {b q ε A ρ l : ℝ} {d : PlaneBounds}
    {m N P : ℕ} {τ x : Family → ℝ}

/-- Strengthen the conclusion without replacing the development, the
charts, their traces or the first incomplete slice. -/
theorem Ball.strengthen {K : ℝ} {p₀ : Family → Localization.Profile}
    {post : SurfaceData → ℝ → Prop}
    (H : Ball b q ε ρ A K m N P V d p₀ τ x l)
    (step : ∀ (T : SurfaceData) t, (∀ i, TorusPeriodic (T i)) → (∀ i, Continuous (T i)) →
      BranchGaps b q ε K V T → (∀ i y, t ≤ T i y) → post T t) :
    BallWith post b q ε ρ A K m N P V d p₀ τ x l := by
  obtain ⟨op,zero,run⟩ := H
  refine ⟨op,zero,?_⟩
  intro Z hZ
  obtain ⟨div,u,tr,safe,T,X,R,t,roof,sl,lo,hi,disj,loc,g,first,_,rest⟩ := run Z hZ
  exact ⟨div,u,tr,safe,T,X,R,t,roof,sl,lo,hi,disj,loc,g,first,step T t roof.time
    (fun i => (roof.location i).smooth.continuous) g sl.minimum.1,rest⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Ball.strengthen
