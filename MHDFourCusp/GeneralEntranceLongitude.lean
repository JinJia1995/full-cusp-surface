import MHDFourCusp.GeneralEntranceBothFaces
import MHDFourCusp.GeneralEntranceCentral

/-!
# The physical entrance longitude at any signed pressure label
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
local notation (name := entryLongitude) "Σ₁" => Sample c i B J N k n

theorem time_slice (s : Sample c i B J N k n) : s.u ∈ Ico (s.t-s.w) s.t :=
  ⟨(sub_le_sub_left s.ready.inlet.radius.2 s.t).trans s.old.1.1.le,s.old.1.2⟩

theorem tip_travel (s : Sample c i B J N k n) :
    |s.ray (s.u,s.a)-s.x| ≤ 2*(s.t-s.u) := by
  have h := s.ready.inlet
  have lim : Tendsto (fun v => s.ray (v,s.a)) (𝓝[<] s.t) (𝓝 s.x) :=
    (continuous_snd.tendsto (s.t,s.x)).comp h.face.singular.1
  have top : Tendsto id (𝓝[<] s.t) (𝓝 s.t) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub lim).abs
    (tendsto_const_nhds.mul (top.sub_const s.u)) ?_
  filter_upwards [Ioo_mem_nhdsLT s.time_slice.2] with v hv
  have center : |s.a-s.a| ≤ s.w := by
    rw [sub_self,abs_zero]
    exact h.radius.1.le.trans h.radius.2
  have att (w) (hw : w ∈ Icc s.u v) := (h.band.strip w
    ⟨s.time_slice.1.trans hw.1,hw.2.trans_lt hv.2⟩ s.a center).2.2.1
  have hd (w : ℝ) (hw : w ∈ Icc s.u v) :
      HasDerivWithinAt (fun r => s.ray (r,s.a))
        (fderiv ℝ s.ray (w,s.a) (1,0)) (Icc s.u v) w :=
    ((att w hw).characteristic.diff.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_id w).prodMk (hasDerivAt_const w s.a))).hasDerivWithinAt
  have hb (w : ℝ) (hw : w ∈ Icc s.u v) : ‖fderiv ℝ s.ray (w,s.a) (1,0)‖ ≤ 2 := by
    rw [Real.norm_eq_abs,ray,(att w hw).characteristic.flow.self_of_nhds]
    exact (h.bg.bound i _ (att w hw).below).le
  have step := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1.le)] at step
  exact (abs_sub_comm _ _).le.trans step

theorem label_travel (s : Sample c i B J N k n) :
    |s.ray (s.u,s.a₀)-s.ray (s.u,s.a)| ≤ B*|s.a₀-s.a| := by
  let I := Icc (s.a-s.w) (s.a+s.w)
  have hy : |s.a₀-s.a| ≤ s.w := (s.ready.inlet.original s.old).1
  have strip (z : ℝ) (hz : z ∈ I) := s.ready.inlet.band.strip s.u s.time_slice z
    (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  have hd (z) (hz : z ∈ I) :
      HasDerivWithinAt (fun y => s.ray (s.u,y)) (spacing s.ray (s.u,z)) I z :=
    (((strip z hz).2.2.1.characteristic.diff.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z s.u).prodMk (hasDerivAt_id z)))).hasDerivWithinAt
  have price (z) (hz : z ∈ I) : ‖spacing s.ray (s.u,z)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact (show |spacing s.ray (s.u,z)| ≤ B*1 from
      (strip z hz).2.2.2.2.1 .spacing 0 0 (Nat.zero_le _)).trans (mul_one _).le
  have hp := (abs_nonneg _).trans hy
  have h₀ : s.a ∈ I := ⟨sub_le_self _ hp,le_add_of_nonneg_right hp⟩
  have h₁ : s.a₀ ∈ I := ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩
  simpa only [Real.norm_eq_abs] using
    ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd price h₀ h₁)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.time_slice
#print axioms MHDFourCusp.MHD.General.Entry.Sample.tip_travel
#print axioms MHDFourCusp.MHD.General.Entry.Sample.label_travel
