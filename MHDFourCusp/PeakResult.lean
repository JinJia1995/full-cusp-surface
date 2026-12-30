import MHDFourCusp.PeakMoving
import MHDFourCusp.GeneralFormationCharts

/-!
# Timing estimates and physical charts for the same perturbed solution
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

variable {V : ℝ → ℝ} {ε ρ A K l : ℝ} {d : PlaneBounds} {m N L : ℕ}
    {a τ t x : Family → ℝ} {post next : SurfaceData → Prop}
    {prior : Family → Family → Prop}

/-- One greatest development for the physical datum with pressure ψ,
velocity V and an arbitrary perturbation in the compatible ball. -/
def Result (m N L : ℕ) (A ρ ε : ℝ) (V : ℝ → ℝ) (post : SurfaceData → Prop) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^L)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^L) ∧
  ∀ Z ∈ Metric.ball (0 : H N) (ε^L),
    let ξ := representative (embed N Z)
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∃ u : Development (Cauchy.problem (Metric.ball (background b₀) ρ)
        (cauchyDatum b₀ (data V) ε ξ)),
      (∀ w z, u.sol (event 0 w z) = background b₀ + ε • Prescribed.acoustic (ψ w) (V w) +
        ξ (Cartesian.joinSpace 2 (w,z))) ∧
      (∀ z ∈ u.dom, 0 < u.sol z p) ∧
      ∃ d p₀ τ x T X R t, RoofResult u b₀ ε ρ d p₀ τ x T X R ∧
        CompleteSlice u T X t (regularSlice u b₀ ρ) ∧
        Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
        (∀ w z, event t w z ∉ u.dom ↔ ∃ i, t = T i z ∧ w = X i z) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × FullCover.Angles => R z.1 z.2) ∧
        post T ∧ ∀ i, ∃ B D e, IncomingSurface m u i B D e b₀ ε (τ i-ε^50) (T i) (X i) ∧
          Comparison.PhysicalChart m u i e A b₀ ε (τ i-ε^50) (T i) (X i)

theorem Result.add (h : Result m N L A ρ ε V post)
    (step : ∀ T, (∀ i, TorusPeriodic (T i)) → (∀ i, Continuous (T i)) → post T → next T) :
    Result m N L A ρ ε V next := by
  obtain ⟨op,zero,all⟩ := h
  refine ⟨op,zero,?_⟩
  intro Z hz
  obtain ⟨div,u,tr,pos,d,p₀,τ,x,T,X,R,t,roof,sl,disj,miss,reg,b,hits⟩ := all Z hz
  exact ⟨div,u,tr,pos,d,p₀,τ,x,T,X,R,t,roof,sl,disj,miss,reg,
    step T roof.time (fun i => (roof.location i).smooth.continuous) b,hits⟩

def Timing (V : ℝ → ℝ) (a τ : Family → ℝ) (ε K : ℝ) (T : SurfaceData) : Prop :=
  ∀ i y, |T i y - (τ i/ε+corr (data V) i (a i) (τ i))| ≤ K*ε

theorem timed (h : InitialTest (background b₀) (data V) a τ)
    (hood : Cauchy.Neighborhood (Metric.ball (background b₀) ρ))
    (g : ChartBall A m d (timingData critical_mem h) t x l N L b₀ ε ρ (data V) prior) :
    Result m N L A ρ ε V (Timing V a τ ε (2*d.C+3)) := by
  obtain ⟨B,D,e,op,zero,go⟩ := g
  refine ⟨op,zero,?_⟩
  intro Z hz
  obtain ⟨_,_,div,_,_,u,tr,T,X,R,t₀,roof,sl,_,_,disj,_,_,reg,hits⟩ := go Z hz
  refine ⟨div,u,tr,fun _ h => (hood.safe (u.safe h)).1,d,_,_,x,T,X,R,t₀,
    roof,sl,disj,fun w z => (sl.missing w z).1,reg,?_,fun i => ⟨B i,D i,e i,hits i⟩⟩
  intro i y
  have h₀ := ((roof.expansion i).1 y 0 (by decide)).1
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
  exact h₀

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Result.add
#print axioms MHDFourCusp.MHD.General.OnePeak.timed
