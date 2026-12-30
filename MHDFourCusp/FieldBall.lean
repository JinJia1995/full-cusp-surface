import MHDFourCusp.FieldLocation
import MHDFourCusp.GeneralPhysicalChartBall

/-!
# One pressure datum, the full compatible ball and all four incoming surfaces
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

variable {V : ℝ → ℝ} {b q ε S A ρ l : ℝ} {d : PlaneBounds}
    {m N P : ℕ} {τ x : Family → ℝ} {prior : Family → Family → Prop}

/-- The constants A, d and K are shared across the full ball. The time
comparison concerns the same development and the same four charts as
the first incomplete slice. -/
def BallWith (post : SurfaceData → ℝ → Prop) (b q ε ρ A K : ℝ) (m N P : ℕ) (V : ℝ → ℝ) (d : PlaneBounds)
    (p₀ : Family → Localization.Profile) (τ x : Family → ℝ) (l : ℝ) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N Z)
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∃ u : Development (Cauchy.problem (Metric.ball (background b) ρ)
        (cauchyDatum b (pulse V) ε ξ)),
      (∀ w z, u.sol (event 0 w z) = background b + ε • Prescribed.acoustic (V w) 0 +
        ξ (Cartesian.joinSpace 2 (w,z))) ∧
      (∀ z ∈ u.dom, 0 < u.sol z p) ∧
      ∃ T X R t, RoofResult u b ε ρ d p₀ τ x T X R ∧
        CompleteSlice u T X t (regularSlice u b ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
        Location b q ε (2*d.C+3) V T X ∧ BranchGaps b q ε K V T ∧
        First b (strength V q) ε K T t ∧ post T t ∧
        (∀ w z, event t w z ∉ u.dom ↔ ∃ i, t = T i z ∧ w = X i z) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × FullCover.Angles => R z.1 z.2) ∧
        ∀ i, ∃ B D e, IncomingSurface m u i B D e b ε (τ i-ε^50) (T i) (X i) ∧
          Comparison.PhysicalChart m u i e A b ε (τ i-ε^50) (T i) (X i)

/-- The uniform comparison, before recentering around b₀ + ν ε. -/
def Ball := BallWith (fun _ _ => True)

theorem ball (h : Shape V q) (hb : b ∈ fields) (he : ε ∈ Ioo (0:ℝ) 1)
    (hs : 0 < S) (bound : ∀ i, |shift b V q i| ≤ S)
    (hood : Cauchy.Neighborhood (Metric.ball (background b) ρ))
    (H₀ : ChartBall A m d (prediction h hb) τ x l N P b ε ρ (pulse V) prior) :
    Ball b q ε ρ A (2*(2*d.C+3+S)) m N P V d (prediction h hb) τ x l := by
  obtain ⟨B,D,e,op,zero,solve⟩ := H₀
  refine ⟨op,zero,?_⟩
  intro Z hz
  obtain ⟨_,_,div,_,_,u,trace,T,X,R,t,roof,sl,lo,hi,disj,_,_,reg,hits⟩ := solve Z hz
  have hc := d.positive.2.2.2.2.2.2
  have loc := locate h hb roof.expansion
  have g := loc.compare h hb he (by positivity) hs bound
  exact ⟨div,u,trace,fun _ hz => (hood.safe (u.safe hz)).1,T,X,R,t,roof,sl,lo,hi,
    disj,loc,g,g.first h.amplitude he.1 (by positivity) sl.minimum.1,trivial,
    fun w z => (sl.missing w z).1,reg,fun i => ⟨B i,D i,e i,hits i⟩⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.ball
