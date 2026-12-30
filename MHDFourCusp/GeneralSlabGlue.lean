import MHDFourCusp.GeneralSlabScale
import MHDFourCusp.GeneralDevelopment
import MHDFourCusp.PressureLeibniz
import FullCuspLocalBox

/-!
# Comparison and gluing on the entire periodic cylinder

A backward box reaching the initial plane stays in both disks. This
proves equality in a neighborhood, one-sided on the initial plane,
before taking any derivative of the pointwise selection.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General.Slab
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Point Space)
open Divergence (Field SolvesAt)
open CartesianEnergy (asDatum)
open Cartesian (spaceProj time)
open scoped ContDiff

variable {f : Space → State} {x y : Space} {b r T σ C : ℝ} {m : ℕ} {u v : Field}

theorem Disk.agree (hx : Disk f b r T σ C m x u) (hy : Disk f b r T σ C m y v)
    (hood : Cauchy.Neighborhood (Metric.ball (background b) r))
    (speed : SpeedBound (Cauchy.problem (Metric.ball (background b) r) (asDatum f)) metric
      (Metric.ball (background b) r) (7/4))
    (wide : 2*T+2 < σ/2) {p : Point} (ht : time 2 p ∈ Ico 0 T)
    (closeX : ‖spaceProj 2 p-x‖ ≤ 1) (closeY : ‖spaceProj 2 p-y‖ ≤ 1) :
    u p = v p := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have both (q : Point) (near : ‖spaceProj 2 q-spaceProj 2 p‖ < 2*T+1)
      (a : Space) (ha : ‖spaceProj 2 p-a‖ ≤ 1) : ‖spaceProj 2 q-a‖ < σ/2 := by
    have h := dist_triangle (spaceProj 2 q) (spaceProj 2 p) a
    simp only [dist_eq_norm] at h
    linarith only [h,near,ha,wide]
  rcases ht.1.eq_or_lt with h|pos
  · have small : ‖spaceProj 2 p - spaceProj 2 p‖ < 2*T+1 := by simp only [sub_self,norm_zero]; positivity
    exact (hx.trace p h.symm (both p small _ closeX)).trans
      (hy.trace p h.symm (both p small _ closeY)).symm
  let π := FullAtlas.Overlap.π (n := 2)
  let l : Space := fun j => π j p-((7/4)*time 2 p+1)
  let a : Space := fun j => π j p+((7/4)*time 2 p+1)
  have inside (j : Fin 3) :
      l j+(7/4)*time 2 p < π j p ∧ π j p < a j-(7/4)*time 2 p := by
    dsimp only [l,a]
    constructor <;> linarith
  refine FullRestart.slab_compare (Q := Cauchy.problem (Metric.ball (background b) r) (asDatum f))
    (p := p) (U := u) (V := v) (symmetric_on hood.openSet hood.pressure)
    (by norm_num) speed pos inside ?_
  intro q hq
  have htime : time 2 q ∈ Icc 0 (time 2 p) := hq.1
  have t : time 2 q ∈ Ico 0 T := ⟨htime.1,htime.2.trans_lt ht.2⟩
  have near : ‖spaceProj 2 q-spaceProj 2 p‖ < 2*T+1 := by
    rw [pi_norm_lt_iff (by positivity : 0 < 2*T+1)]
    intro j
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
    change -(2*T+1) < π j q - π j p ∧ π j q - π j p < 2*T+1
    have hj : l j+(7/4)*time 2 q ≤ π j q ∧ π j q ≤ a j-(7/4)*time 2 q := hq.2 j
    dsimp only [l,a] at hj
    constructor <;> linarith only [ht.2,hT,htime.1,hj.1,hj.2]
  have px := both q near _ closeX
  have py := both q near _ closeY
  obtain ⟨su,hu,_⟩ := hx.live q t px
  obtain ⟨sv,hv,_⟩ := hy.live q t py
  exact ⟨su,su,sv,hx.smooth.contDiffAt.of_le (by simp),hy.smooth.contDiffAt.of_le (by simp),
    (equations_iff hu.1 (fderiv ℝ u q Divergence.dt) (Divergence.spatial u q)).mpr
      (Divergence.physical_at hu),
    (equations_iff hv.1 (fderiv ℝ v q Divergence.dt) (Divergence.spatial v q)).mpr
      (Divergence.physical_at hv),
    fun h => (hx.trace q h px).trans (hy.trace q h py).symm⟩

theorem projection (t x : ℝ) (z : FullCover.Angles) :
    spaceProj 2 (FullAtlas.event t x z) = Cartesian.joinSpace 2 (x,z) := by
  funext i
  cases i using Fin.cases with
  | zero => exact FullAtlas.long_event t x z
  | succ j => exact congrFun (FullAtlas.transverse_event t x z) j

def select (V : Space → Field) (p : Point) := V (spaceProj 2 p) p

theorem periodic {V : Space → Field} (hf : GraphStep.Periods f)
    (shift : ∀ a, Function.Periodic f a → ∀ x p, V (x+a) (p+Cartesian.spatial 2 a) = V x p)
    (i : Fin 2) (p : Point) : select V (Cauchy.shift i p) = select V p := by
  let a := (2*Real.pi) • (Pi.single i.succ 1 : Space)
  have eq : Cauchy.shift i p = p+Cartesian.spatial 2 a := by
    unfold a
    rw [Cauchy.shift,map_smul,Cartesian.spatial_single]
  rw [select,select,eq,map_add,Cartesian.spaceProj_spatial]
  exact shift a (hf i) _ _

theorem glue {V : Space → Field}
    (hood : Cauchy.Neighborhood (Metric.ball (background b) r))
    (speed : SpeedBound (Cauchy.problem (Metric.ball (background b) r) (asDatum f)) metric
      (Metric.ball (background b) r) (7/4))
    (hT : 0 < T) (wide : 2*T+2 < σ/2)
    (hf : GraphStep.Periods f) (all : ∀ x, Disk f b r T σ C m x (V x))
    (shift : ∀ a, Function.Periodic f a → ∀ x p, V (x+a) (p+Cartesian.spatial 2 a) = V x p) :
    Cauchy.Regular (Metric.ball (background b) r) (asDatum f) (fun _ _ => T) (select V) ∧
      ∀ p ∈ Cauchy.under (fun _ _ => T), 0 < time 2 p →
        ContDiffAt ℝ ∞ (select V) p ∧ ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m →
          ‖PressureWord.jet α (select V) p‖ ≤ (σ⁻¹)^α.length*C := by
  have center (p : Point) : ‖spaceProj 2 p-spaceProj 2 p‖ < σ/2 := by
    rw [sub_self,norm_zero]
    linarith only [wide,hT]
  have germ (p : Point) (hp : p ∈ Cauchy.under (fun _ _ => T)) :
      select V =ᶠ[𝓝[world 2] p] V (spaceProj 2 p) := by
    have roof : ∀ᶠ q in 𝓝 p, time 2 q < T :=
      (time 2).continuous.continuousAt.eventually_lt continuousAt_const hp.2
    have near : ∀ᶠ q in 𝓝 p, ‖spaceProj 2 q-spaceProj 2 p‖ < 1 :=
      ((spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm.eventually_lt
        continuousAt_const (by simp)
    rw [Filter.EventuallyEq,eventually_nhdsWithin_iff]
    filter_upwards [roof,near] with q hq hx
    intro hw
    exact (all _).agree (all _) hood speed wide ⟨hw,hq⟩ (by simp) hx.le
  have inside (p : Point) (hp : p ∈ Cauchy.under (fun _ _ => T)) (ht : 0 < time 2 p) :
      select V =ᶠ[𝓝 p] V (spaceProj 2 p) := by
    have h := germ p hp
    rwa [nhdsWithin_eq_nhds.mpr (world_nhds ht)] at h
  refine ⟨⟨fun p hp => ((all _).live p hp (center p)).1,?_,fun i p _ => periodic hf shift i p,
    ?_,?_⟩,?_⟩
  · intro x y
    rw [select,(all _).trace _ (FullAtlas.time_event _ _ _) (center _),projection]
    rfl
  · intro p hp
    exact ((all _).smooth.contDiffAt.of_le (by simp)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
      (germ p hp) hp.1
  · intro p hp ht
    have h := inside p hp ht
    have sol := ((all _).live p hp (center p)).2.1
    have space : Divergence.spatial (select V) p = Divergence.spatial (V (spaceProj 2 p)) p := by
      funext j
      rw [Divergence.spatial,Divergence.spatial,h.fderiv_eq]
    rw [space,h.fderiv_eq,h.eq_of_nhds]
    exact Divergence.physical_at sol
  intro p hp ht
  have h := inside p hp ht
  refine ⟨(all _).smooth.contDiffAt.congr_of_eventuallyEq h,?_⟩
  intro α ha hn
  rw [(PressureWord.jet_congr h α).eq_of_nhds]
  exact ((all _).live p hp (center p)).2.2 α ha hn

end MHDFourCusp.MHD.General.Slab
end
#print axioms MHDFourCusp.MHD.General.Slab.Disk.agree
#print axioms MHDFourCusp.MHD.General.Slab.glue
