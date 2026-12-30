import MHDFourCusp.GeneralEntrancePacked
import MHDFourCusp.ScaleSelection

/-!
# A common unit pressure branch for nearby backgrounds and small amplitudes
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
local notation (name := entryNeighborhood) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen Slopes)
open Pressure (normalized)
variable {u : State} {r : ℝ} {e : Eigen}

def radiusSet (u : State) (r : ℝ) := Metric.closedBall (u,(0 : Slopes)) r

structure Window (i : Family) (e : Eigen) (u : State) (r : ℝ) : Prop extends
    BranchOn i e (radiusSet u r) where
  pos : 0 < r
  row : e.ℓ = coord p
  live : ∀ w ∈ radiusSet u r, ContDiffAt ℝ ∞ e.speed w ∧ e.Regular w ∧ w.1 ∈ oblique
  plane : ∀ v ∈ Metric.closedBall u r, e.Magnetosonic i v 1

theorem unit_window (he : e.Magnetosonic i u 1) (hu : u ∈ oblique) :
    ∃ r > (0:ℝ), Window i e u r := by
  have near : ∀ᶠ w : Args in 𝓝 (u,0), ContDiffAt ℝ ∞ e.speed w ∧
      ContDiffAt ℝ ∞ e.vector w ∧ e.Regular w ∧ w.1 ∈ oblique ∧ e.Magnetosonic i w.1 1 := by
    have h₀ : ∀ᶠ v in 𝓝 u, v ∈ oblique ∧ e.Magnetosonic i v 1 :=
      Eventually.and (oblique_open.mem_nhds hu) he.nearby
    filter_upwards [he.smooth, (continuous_fst.tendsto (u,(0:Slopes))).eventually h₀] with w h g
    exact ⟨h.1,h.2.1,h.2.2.1,g⟩
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  have row : Pressure.row 1 = coord p := by simp [Pressure.row]
  refine ⟨r,hr,⟨⟨isCompact_closedBall _ _,convex_closedBall _ _,
    fun _ hw => (h hw).2.1, ?_⟩,hr,he.signed.trans row,?_,?_⟩⟩
  · intro v hv
    filter_upwards [(h hv).2.2.2.2.flat] with w hw
    rw [hw.2,row]
  · exact fun w hw => ⟨(h hw).1,(h hw).2.2.1,(h hw).2.2.2.1⟩
  · intro v hv
    have H : (v,(0 : Slopes)) ∈ radiusSet u r := by
      simpa only [radiusSet,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_le_iff,
        hr.le,and_true] using hv
    exact (h H).2.2.2.2

theorem window_at (i : Family) (hu : u ∈ oblique) :
    ∃ (e : Eigen) (r : ℝ), Window i e u r := by
  obtain ⟨e,he⟩ := PressureRows.Eigen.magnetosonic i hu one_ne_zero
  obtain ⟨r,_,h⟩ := unit_window he hu
  exact ⟨e,r,h⟩

theorem fit (s : Σ₁) {C : ℝ} (hB : B ≤ C)
    (hs : ‖s.ε⁻¹ • (s.resolved s.target - background s.b)‖ ≤ C)
    (hy : ‖s.ε⁻¹ • (fun j => s.cross j s.target : Slopes)‖ ≤ C)
    (hb : dist (background s.b) u ≤ r/2) (small : C*s.ε ≤ r/2) :
    s.Both (radiusSet u r) := by
  have hr := (dist_nonneg.trans hb)
  have conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
      (hx : ‖s.ε⁻¹ • x‖ ≤ C) : ‖x‖ ≤ r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),← div_eq_inv_mul] at hx
    exact ((div_le_iff₀ s.pos).mp hx).trans small
  have old : dist (s.baseAt s.target) (background s.b) ≤ r/2 := by
    rw [baseAt,Function.comp_apply,s.return_at,basic,s.proj,dist_eq_norm]
    exact s.close.trans ((mul_le_mul_of_nonneg_right hB s.pos.le).trans small)
  have new : dist (s.resolved s.target) (background s.b) ≤ r/2 :=
    by rw [dist_eq_norm]; exact conv hs
  simp only [Both,radiusSet,Metric.mem_closedBall,tiltedArgs,planarArgs,Prod.dist_eq,
    max_le_iff,dist_zero_right,norm_zero]
  exact ⟨⟨(dist_triangle _ _ _).trans ((add_le_add new hb).trans_eq (add_halves _)), (conv hy).trans
    (by linarith only [hr])⟩,(dist_triangle _ _ _).trans ((add_le_add old hb).trans_eq
      (add_halves _)),by linarith only [hr]⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.unit_window
#print axioms MHDFourCusp.MHD.General.Entry.Sample.window_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.fit
