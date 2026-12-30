import MHDFourCusp.GeneralPhysicalExample
import MHDFourCusp.GeneralPhysicalPower
import MHDFourCusp.GeneralPhysicalFirstPoint

/-!
# Four-family formation for an explicit three-dimensional perturbation of the original profile
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open CartesianEnergy.Sobolev (H supported crossWave crossWave_ray power_mem_ball
  representative embed TransverseChange wave_changes surface)
open Comparison (RoofResult CompleteSlice regularSlice IncomingSurface PhysicalLimits)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

/-- A single fixed smooth wave, scaled by ε^(P+1), for every sufficiently
small ε. The datum is supported relative to the background. The two
transverse variations and the first missing points refer to the same
greatest development as the four incoming limits. -/
theorem formation_cross_wave (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
      ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      let a := ε^(P+1)
      ∃ Z ∈ Metric.ball (0 : H N) (ε^P), Z ≠ 0 ∧ Z ∈ supported N 2 ∧
        representative (embed N Z) = a • crossWave ∧
      ∃ τ y x l G H₀ U,
        PlaneResult 1 profile ε ρ d Linearized.timingData τ y x l G H₀ U ∧
      ∃ u : Development (Cauchy.problem (Metric.ball (background 1) ρ)
          (cauchyDatum 1 profile ε (a • crossWave))),
        (∀ s z, u.sol (event 0 s z) = background 1 + ε • profile s +
          a • crossWave (Cartesian.joinSpace 2 (s,z))) ∧
        TransverseChange (fun z => u.sol (event 0 0 z)) ∧
      ∃ T Y R t, RoofResult u 1 ε ρ d Linearized.timingData τ x T Y R ∧
        CompleteSlice u T Y t (regularSlice u 1 ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        (∀ i j : Family, j.index < i.index →
          ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w)) ∧
        (∃ y, t = T .rightFast y) ∧ (∀ i y, t = T i y → i = .rightFast) ∧
        (∀ s z, event t s z ∉ u.dom ↔ t = T .rightFast z ∧ s = Y .rightFast z) ∧
        ContDiff ℝ (max m 16+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, ∃ b c e, IncomingSurface (max m 16) u i b c e 1 ε (τ i-ε^50) (T i) (Y i) ∧
          PhysicalLimits u i e A 1 ε (τ i-ε^50) (T i) (Y i) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,applyN⟩ := formation_example m
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,applyρ⟩ := applyN N hN
  obtain ⟨Z,scale⟩ := crossWave_ray (N := N) (by omega)
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,applyε⟩ := applyρ ρ hρ
  refine ⟨A,hA,min ε₀ (1/(‖Z‖+1)),lt_min hε₀ (by positivity),?_⟩
  intro ε hε a
  obtain ⟨tiny,small⟩ := lt_min_iff.mp hε.2
  have pa : 0 < a := pow_pos hε.1 _
  have mem := power_mem_ball Z P hε.1 small
  obtain ⟨support,eq,nz⟩ := scale a
  obtain ⟨τ,y,x,l,G,H₀,U,plane,b,c,e,_,_,solve⟩ := applyε ε ⟨hε.1,tiny⟩
  refine ⟨a • Z,mem,nz pa,support,eq,τ,y,x,l,G,H₀,U,plane,?_⟩
  have get := solve (a • Z) mem
  dsimp only at get
  rw [eq] at get
  obtain ⟨_,_,_,_,_,u,trace,T,Y,R,t,roof,sl,lo,hi,disj,order,first,reg,limits⟩ := get
  obtain ⟨hit,only,missing⟩ := sl.only_seven first
  refine ⟨u,trace,?_,T,Y,R,t,roof,sl,lo,hi,disj,order,hit,only,missing,reg,
    fun i => ⟨b i,c i,e i,limits i⟩⟩
  have start : (fun z => u.sol (event 0 0 z)) =
      fun z => background 1 + ε • profile 0 + a • crossWave (Cartesian.joinSpace 2 (0,z)) :=
    funext (trace 0)
  rw [start]
  exact wave_changes _ pa

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.formation_cross_wave
