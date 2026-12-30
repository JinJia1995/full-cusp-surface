import MHDFourCusp.GeneralRestartReach
import MHDFourCusp.GeneralSlabMaximal
import MHDFourCusp.RegularDevelopment

/-!
# Every strictly interior point lies on a complete regular portion
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
variable {ρ l : ℝ} {t x : Family → ℝ} {S : Set State}

theorem roof (h : Envelope t x l r B G) (hl : ε^50 < l)
    (hs : ε^50/2 < s) (hs' : s ≤ ε^50) :
    Roof ε G (lowered G s) := by
  have pos (y) : 0 < lowered G s y :=
    sub_pos.mpr (hs'.trans_lt (hl.trans_le (h.graph.bounds y).1))
  have smooth : ContDiff ℝ ∞ (lowered G s) := h.graph.smooth.sub contDiff_const
  have slope : PlaneFlow.Slope (lowered G s) := by
    intro y z
    simp only [lowered,sub_sub_sub_cancel_right]
    exact h.graph.slope _ _
  obtain ⟨D,hd⟩ := h.graph.tail
  exact ⟨⟨⟨smooth.of_le (by decide),fun y => (pos y).le,Regional.deriv_bound slope⟩,
    fun y => sub_lt_sub_left hs (G y)⟩,smooth,pos,
    D,l-s,fun y hy => congrArg (· - s) (hd y hy.le)⟩

theorem covered (h : Envelope t x l r B G) (he : 0 < ε) (hl : ε^50 < l)
    {z} (hz : z ∈ openRoof (lowered G (ε^50/2))) :
    ∃ R, Roof ε G R ∧ z ∈ openRoof R := by
  have hj : ε^50/2 < G (axis z)-clock z := by
    have hh : clock z < G (axis z)-ε^50/2 := hz.2
    linarith only [hh]
  obtain ⟨u,hu,hm⟩ := exists_between (lt_min (half_lt_self (pow_pos he 50)) hj)
  exact ⟨_,roof h hl hu (hm.le.trans (min_le_left _ _)),
    hz.1,show clock z < G (axis z)-u from by linarith only [hm.trans_le (min_le_right _ _)]⟩

theorem Stage.regular (v : Stage β R 1 (General.datum β φ ε ξ) V)
    (hs : ∀ z, Closed R 1 z → V z ∈ S) :
    Cauchy.Regular S (cauchyDatum β φ ε ξ) (fun x _ => R x) V := by
  refine ⟨fun z hz => hs z (openRoof.closed hz),?_,?_,?_,?_⟩
  · intro x y
    have ht : clock (FullAtlas.event 0 x y) = 0 := FullAtlas.time_event _ _ _
    rw [← GraphStep.event_of_point (FullAtlas.event 0 x y),ht,Slab.projection]
    exact v.initial (Cartesian.joinSpace 2 (x,y))
  · exact fun i z _ => v.periodic i z
  · exact fun _ _ => (v.smooth.contDiffAt.of_le (by simp)).contDiffWithinAt
  · exact fun z hz _ => Divergence.physical_at (v.solves z (openRoof.closed hz)).self_of_nhds

theorem datum_div (hφ : PlaneProfile φ) (β ε : ℝ)
    (hd : ∀ z, DifferentiableAt ℝ ξ z) (hξ : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∀ z, Divergence.datumDiv (MaterialPath.datum (cauchyDatum β φ ε ξ)) z = 0 := by
  intro z
  rw [cauchyDatum,CartesianEnergy.unwrap,divergence hφ β ε (hd z),hξ]

theorem safe_graph (h : Slab.Safe c) (hβ : β ∈ fields) :
    GraphStep.Safe (Metric.closedBall (background β) c) :=
  fun _ hz => ⟨(h β hβ hz).1.1,((h β hβ hz).2.1 0).le⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.roof
#print axioms MHDFourCusp.MHD.General.Comparison.covered
#print axioms MHDFourCusp.MHD.General.Comparison.Stage.regular
#print axioms MHDFourCusp.MHD.General.Comparison.datum_div
#print axioms MHDFourCusp.MHD.General.Comparison.safe_graph
