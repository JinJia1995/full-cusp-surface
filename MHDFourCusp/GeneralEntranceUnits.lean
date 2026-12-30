import MHDFourCusp.GeneralEntranceSpectrum

/-!
# Monotonicity of normalized jets and spectral clearance for a larger unit
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryUnits) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Slopes Eigen)
open PressureWord.LowerMatrix (normalized units)
variable {ε η r a R : ℝ} {u : State}

theorem normalized_anti (hε : 0 < ε) (hη : ε ≤ η) (z : PressureWord.Q) :
    ‖normalized η z‖ ≤ ‖normalized ε z‖ := by
  simp only [normalized,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε,
    abs_of_pos (hε.trans_le hη)]
  exact max_le_max le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hε hη) ((norm_nonneg _).trans (le_max_left _ _))))

theorem normalized_jet_anti {f : Point → PressureWord.Q} {x : Point}
    (hf : ContDiffAt ℝ ∞ f x) (hε : 0 < ε) (hη : ε ≤ η) (α : Word) :
    ‖PressureWord.jet α (normalized η ∘ f) x‖ ≤ ‖PressureWord.jet α (normalized ε ∘ f) x‖ := by
  change ‖PressureWord.jet α (fun y => units η (f y)) x‖ ≤ ‖PressureWord.jet α (fun y => units ε (f y)) x‖
  rw [jet_linear hf,jet_linear hf]
  exact normalized_anti hε hη _

theorem spectral_ball {z : PressureWord.Q} (hz : ‖z‖ ≤ R)
    (hu : dist (z.1,z.2.1.2) (u,0) ≤ 3*r/8)
    (ha : a ≤ r/8) (ha₁ : a ≤ 1) :
    Metric.closedBall z a ⊆ spectralSet u r (R+1) := by
  intro y hy
  have hv := Metric.mem_closedBall.mp hy
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    have hh := norm_sub_norm_le y z
    rw [← dist_eq_norm] at hh
    linarith only [hh,hz,ha₁,hv]
  · change dist (y.1,y.2.1.2) (u,0) ≤ r/2
    have h : dist (y.1,y.2.1.2) (z.1,z.2.1.2) ≤ a := by
      rw [Prod.dist_eq,max_le_iff]
      rw [Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff] at hv
      exact ⟨hv.1,hv.2.1.2⟩
    exact (dist_triangle _ _ _).trans ((add_le_add h hu).trans (by linarith only [ha]))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.normalized_anti
#print axioms MHDFourCusp.MHD.General.Entry.Sample.normalized_jet_anti
#print axioms MHDFourCusp.MHD.General.Entry.Sample.spectral_ball
