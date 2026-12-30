import MHDFourCusp.OrderSurfaces
import MHDFourCusp.GeneralPhysicalChartBall

/-!
# Prescribed orders on a full compatible Sobolev ball
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open MeasureTheory Comparison
open FullBoundary (Development)
open FullAtlas (event)
open MHDFourCusp.Cauchy (SurfaceData)
open PressureWord.Top.Joint.Fiber (PencilBounds)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open CartesianEnergy.FiniteLimit
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
variable {I : Family → Set ℝ} {a : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A ε ρ δ t₀ : ℝ} {d : PlaneBounds}
    {τ x : Family → ℝ} {m N P : ℕ}

/-- The witnesses for the location and order inequalities are the very
surfaces on the boundary of the greatest development. The finite order N
is fixed. All exponents at least P work at the same threshold. -/
def Layout.OrderedBall (l : Layout I a) (s : Schedule) (A : ℝ) (m : ℕ)
    (d : PlaneBounds) (τ x : Family → ℝ) (t₀ : ℝ) (N P : ℕ) (ε ρ δ : ℝ) : Prop :=
  ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
    ∀ Q ≥ P, IsOpen (Metric.ball (0 : H N) (ε^Q)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^Q) ∧
    ∀ Z ∈ Metric.ball (0 : H N) (ε^Q),
      let ξ := representative (embed N Z)
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
      (∀ z, Divergence.datumDiv ξ z = 0) ∧ ξ =ᵐ[volume] lift (embed N Z) ∧
      (∀ f, Continuous f → f =ᵐ[volume] lift (embed N Z) → f = ξ) ∧
      ∃ v : Development (Cauchy.problem (Metric.ball (background 1) ρ)
        (cauchyDatum 1 (l.datumFamily s) ε ξ)),
      (∀ u z, v.sol (event 0 u z) =
        background 1 + ε • l.datumFamily s u + ξ (Cartesian.joinSpace 2 (u,z))) ∧
      ∃ T Y R t, RoofResult v 1 ε ρ d (l.predict s) τ x T Y R ∧
        CompleteSlice v T Y t (regularSlice v 1 ρ) ∧ t₀-ε^50/2 ≤ t ∧ t ≤ t₀+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        SurfaceOrder (2*d.C+3) ε δ a (targets s) (l.shift s) T Y t ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × FullCover.Angles => R z.1 z.2) ∧
        ∀ i, IncomingSurface m v i (b i) (c i) (e i) 1 ε (τ i-ε^50) (T i) (Y i) ∧
          Comparison.PhysicalChart m v i (e i) A 1 ε (τ i-ε^50) (T i) (Y i)

theorem Layout.Resolved.ball (hr : l.Resolved s (2*d.C+3) δ ε) (hd : 0 < δ)
    (h : ChartBall A m d (l.predict s) τ x t₀ N P 1 ε ρ (l.datumFamily s)
      (fun i j => EarlierBy (l.predict s i) (l.predict s j) (δ/2))) :
    l.OrderedBall s A m d τ x t₀ N P ε ρ δ := by
  obtain ⟨b,c,e,_,_,solve⟩ := h
  refine ⟨b,c,e,?_⟩
  intro Q hQ
  refine ⟨Metric.isOpen_ball,Metric.mem_ball_self (pow_pos hr.small.1 Q),?_⟩
  intro Z hZ
  have old := Metric.ball_subset_ball
    (pow_le_pow_of_le_one hr.small.1.le hr.small.2.le hQ) hZ
  obtain ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,lt,first,reg,hits⟩ :=
    solve Z old
  exact ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,
    hr.surfaces hd (location_of_expansion roof.expansion) lt first,reg,hits⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.ball
