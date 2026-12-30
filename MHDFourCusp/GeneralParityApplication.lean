import MHDFourCusp.GeneralParityDatum
import MHDFourCusp.GeneralPhysicalPower

/-!
# A three-dimensional example with simultaneous first contacts for every allowed field
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open CartesianEnergy.Sobolev (H supported symmetricWave symmetricWave_ray power_mem_ball
  representative embed TransverseChange symmetricWave_changes surface)
open Comparison (RoofResult CompleteSlice regularSlice IncomingSurface PhysicalLimits)
open EqualRates (pulse even prediction Matched)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

/-- One uniform amplitude threshold for every b. At the actual first time,
either both fast families or both slow families attain the minimum, possibly
both pairs. Every minimizing point has its reflected partner on the same
branch. No comparison of the finite time corrections is assumed. -/
theorem formation_paired (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
      ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      let a := ε^(P+1)
      ∃ Z ∈ Metric.ball (0 : H N) (ε^P), Z ≠ 0 ∧ Z ∈ supported N 2 ∧
        representative (embed N Z) = a • symmetricWave ∧
      ∀ b : ↥fields, ∃ τ y x l G H₀ U,
        PlaneResult b (pulse even b) ε ρ d (prediction even b) τ y x l G H₀ U ∧
      ∃ u : Development (Cauchy.problem (Metric.ball (background b) ρ)
          (cauchyDatum b (pulse even b) ε (a • symmetricWave))),
        (∀ s z, u.sol (event 0 s z) = background b + ε • pulse even b s +
          a • symmetricWave (Cartesian.joinSpace 2 (s,z))) ∧
        TransverseChange (fun z => u.sol (event 0 0 z)) ∧
      ∃ T Y R t, RoofResult u b ε ρ d (prediction even b) τ x T Y R ∧
        CompleteSlice u T Y t (regularSlice u b ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        Matched u T Y t ∧
        ContDiff ℝ (max m 16+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, ∃ B C e, IncomingSurface (max m 16) u i B C e b ε (τ i-ε^50) (T i) (Y i) ∧
          PhysicalLimits u i e A b ε (τ i-ε^50) (T i) (Y i) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,applyN⟩ := EqualRates.formation even m
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,applyρ⟩ := applyN N hN
  obtain ⟨Z,scale⟩ := symmetricWave_ray (N := N) (by omega)
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,run⟩ := applyρ ρ hρ
  obtain ⟨ε₀,hε₀,applyε⟩ := run 1 one_pos
  refine ⟨A,hA,min (min ε₀ (EqualRates.threshold d)) (1/(‖Z‖+1)),
    lt_min (lt_min hε₀ (EqualRates.threshold_pos _)) (by positivity),?_⟩
  intro ε hε a
  obtain ⟨both,small⟩ := lt_min_iff.mp hε.2
  obtain ⟨tiny,limit⟩ := lt_min_iff.mp both
  have pa : 0 < a := pow_pos hε.1 _
  have mem := power_mem_ball Z P hε.1 small
  obtain ⟨support,eq,nz⟩ := scale a
  refine ⟨a • Z,mem,nz pa,support,eq,?_⟩
  intro b
  obtain ⟨τ,y,x,l,G,H₀,U,plane,B,C,e,_,_,solve⟩ := applyε ε ⟨hε.1,tiny⟩ b
  refine ⟨τ,y,x,l,G,H₀,U,plane,?_⟩
  have get := solve (a • Z) mem
  dsimp only at get
  rw [eq] at get
  obtain ⟨_,_,_,_,_,u,trace,T,Y,R,t,roof,sl,lo,hi,disj,_,_,reg,limits⟩ := get
  have pair := EqualRates.matched ⟨hε.1,limit⟩ (EqualRates.symmetric_wave b ε a) plane roof sl lo
  refine ⟨u,trace,?_,T,Y,R,t,roof,sl,lo,hi,disj,pair,reg,fun i => ⟨B i,C i,e i,limits i⟩⟩
  have start : (fun z => u.sol (event 0 0 z)) =
      fun z => background b + ε • pulse even b 0 + a • symmetricWave (Cartesian.joinSpace 2 (0,z)) :=
    funext (trace 0)
  rw [start]
  exact symmetricWave_changes _ pa

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.formation_paired
