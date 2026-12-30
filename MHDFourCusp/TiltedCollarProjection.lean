import MHDFourCusp.TiltedCollarDisk
import MHDFourCusp.TiltedCollarSideRay
import MHDFourCusp.TiltedCollarFootChart

/-!
# Restricting the attached spatial disk to a Cartesian pressure ray

The estimate for the projection is an equality in the spatial sup norm.
It keeps both transverse coordinates fixed and does not restrict the time.
The entrance uses one fundamental cell for the domain and the jet bounds.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology
open Cartesian (time spaceProj)
open Fiber (atLabel)
open Fiber.CollarInverse (ChartSample imagePoint chart_foot_data incoming_lift)
open PressureRows (Chart Axis dy db)
open PressureRows.Chart (restartRayAt)
local notation "Y" => Strip.Point 2

variable {P : Problem 2 State} {u : Development P} {q : Chart}
  {n : ℕ} {y : Y} {s t x ε c A B R η : ℝ}

theorem phys_as_label (y : Y) (t x : ℝ) :
    phys y t x = atLabel t (y + (x-y 0) • (Pi.single 0 1 : Y)) := by
  rw [phys,restartRayAt,label_at]
  simp only [atLabel,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
  rfl

theorem phys_distance (q : Chart) (y : Y) (s t x : ℝ) :
    ‖spaceProj 2 (phys y t x) - foot q s y‖ = |x-center q y s| := by
  rw [phys_as_label,projected,foot,imagePoint,add_sub_add_left_eq_sub,
    ← sub_smul,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  simp [center,Pi.norm_single]

theorem small_cross (he : ε ∈ Ioc (0:ℝ) (1/4)) : ε^18 ≤ ε^8/4 := by
  have h : ε^10 ≤ 1/4 :=
    (pow_le_of_le_one he.1.le (by linarith only [he.2]) (by decide)).trans he.2
  simpa only [← pow_add,show (8:ℕ)+10 = 18 by decide,mul_one_div] using
    mul_le_mul_of_nonneg_left h (pow_nonneg he.1.le 8)

theorem Interior.cylinder
    (disk : Interior u q.u s (ε^8/4) (6*ε^50) ε A (n+1) (foot q s y))
    (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    PositiveCylinder q y n A ε s := by
  intro t ht x hx
  have eq : time 2 (phys y t x) = t := by rw [phys_as_label,instant]
  have inDisk := disk (phys y t x) (by rw [eq]; exact ht.1)
    (by rw [eq]; linarith only [ht.2])
    (by rw [phys_distance]; exact (cross_iff.mp hx).trans (small_cross he))
  exact ⟨inDisk.2.1,inDisk.2.2.1,fun β _ hb => inDisk.2.2.2 β hb⟩

/-- The periodicity of the development is needed only for its domain.
The Cartesian representative is periodic even where the development
itself does not prescribe a solution value. -/
theorem Physical.entrance (sys : Physical u q.u η)
    (hA : 0 ≤ A)
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j))
    (core : ∀ z : Y, |z 0| < R → (∀ j : Fin 2, z j.succ ∈ Icc 0 (2*Real.pi)) →
      q.graph (atLabel s z) ∈ u.dom ∧ ChartSample q s c A B ε n z) :
    DataAt q s R c (4^n*A) B ε n ∧ Incoming q s R u.dom := by
  have perDom (j : Axis) (p : Point) : p + (2*Real.pi) • dy j ∈ u.dom ↔ p ∈ u.dom := by
    simpa only [sys.periods] using u.periodic j p
  exact ⟨chart_foot_data hA perΦ perU (fun z hz hy => (core z hz hy).2),
    incoming_lift perΦ perU perDom
      (fun z hz hy => ⟨(core z hz hy).1,(core z hz hy).2.reg⟩)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Interior.cylinder
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Physical.entrance
