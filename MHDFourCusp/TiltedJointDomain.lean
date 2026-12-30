import MHDFourCusp.TiltedChartDomain
import MHDFourCusp.TiltedJointReachEntry

/-! Apply the physical boundary criterion to the maximal tilted atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development world_nhds)
open PressureRows (Chart D db dy Axis label)
open PressureEnergy (Box event)
open Divergence (dt)
open MHDFourCusp.Terminal.EntranceCell.Compression
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {q : Chart} {F : Point → Point} {T : ℝ} {G : Icc a b → ℝ}

private theorem time_of_axes {t : Point →L[ℝ] ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0) :
    t = Cartesian.time 2 := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : (∑ j : Index, x j • Cartesian.e j) = x := by
    funext i
    simp [Cartesian.e,Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [← hx,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul,map_smul]
  congr 1
  cases j with
  | none => exact ht.trans (by simp [Cartesian.time,Cartesian.e])
  | some i =>
    have hz : t (Cartesian.e (some i)) = 0 := by
      cases i using Fin.cases with
      | zero => exact hb
      | succ j => exact hy j
    rw [hz]
    simp [Cartesian.time,Cartesian.e]

/-- Specialization to the actual atlas. Neither the chart nor the
development is required to be defined at a singular graph point. -/
theorem PhysicalCusp.of_runs {B b : Box} {φ g : Point → ℝ} {c : ℝ}
    {t : Point →L[ℝ] ℝ} {G : Cell b → ℝ}
    {sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi} {hg : Tilted.Lapse B g}
    (hc : PhysicalCusp (Tilted.position q φ) (affineClock t (B.start • dt) g) T G)
    (hB : 0 < B.start) (hT : 0 < T)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (runs : ∀ s ∈ Ico 0 T, (Tilted.atlas q u.dom u.sol c sub hg).Runs φ s) :
    CauchyCusp u (Tilted.position q φ) (affineClock t (B.start • dt) g) T G := by
  obtain rfl := time_of_axes ht hb hy
  have eq (s : ℝ) (y : Cell b) :
      affineClock (Cartesian.time 2) (B.start • dt) g (atLabel s y) = Tilted.sectionPoint B g s y :=
    (Tilted.sectionPoint_eq hg s y).symm
  refine hc.on_domain hT ?_ ?_ ?_
  · intro y
    simp only [eq]
    exact (Tilted.atlas q u.dom u.sol c sub hg).path y
  · intro y
    rw [eq,Tilted.sectionPoint]
    have hy' := (hg.size y (sub y.property)).1
    have hc' (s : ℝ) : Cartesian.time 2 (event s y) = s := by
      simp [event,PressureEnergy.vec,Cartesian.e,Cartesian.time]
    rw [hc']
    exact add_pos hB (mul_pos hT hy')
  · intro s hs y
    have h : Tilted.Represents u.dom u.sol (Tilted.position q φ) c (Tilted.sectionPoint B g s y) :=
      (runs s hs).valid s (right_mem_Icc.mpr hs.1) y
    simp only [physicalRay,eq]
    exact ⟨h.inside,h.field⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.PhysicalCusp.of_runs
