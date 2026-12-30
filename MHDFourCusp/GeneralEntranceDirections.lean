import MHDFourCusp.GeneralEntranceSlope

/-!
# Separate orders of the time, transverse and material derivatives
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
local notation (name := entryDirections) "Σ₁" => Sample c i B J N k n

open PressureRows (Axis)

theorem state_local (s : Σ₁) :
    ∀ᶠ y in 𝓝 s.raw, ContDiffAt ℝ ∞ s.basic y := by
  have he : ∀ᶠ y in 𝓝 (planeProj s.raw), ContDiffAt ℝ ∞ s.state y := by
    rw [s.proj]
    exact s.near.mono fun _ h => h.2.2.1.comp _ (contDiffAt_fst.prodMk h.2.2.2)
  exact (planeProj.continuous.continuousAt.eventually he).mono
    fun _ h => h.comp _ planeProj.contDiff.contDiffAt

theorem step_component (s : Σ₁) (u : Index) (l : Slot) :
    ∀ᶠ y in 𝓝 s.raw, step u s.basic y l =
      Commuted.D (planeProj (Cartesian.e u)) (fun q => s.state q l) (planeProj y) := by
  have sm : Mixed.Local (fun q => s.state q l) (planeProj s.raw) := by
    rw [s.proj]; exact s.smooth_state l
  filter_upwards [proj_step sm u,s.state_local] with y h g
  exact (jet_linear g (coord l) [u]).symm.trans h

theorem normal_state :
    SmoothJetBound raw N (fun (s : Σ₁) y => s.ε⁻¹ • step normalIndex s.basic y) := by
  apply all_bits
  intro l
  apply (state_label_words (c := c) (i := i) (B := B) (J := J)
    (N := N) (k := k) (n := n) l).germ
  intro s
  filter_upwards [s.step_component normalIndex l] with y h
  change s.ε⁻¹ * step normalIndex s.basic y l = _
  rw [h,show planeProj (Cartesian.e normalIndex) = (0,1) from planeProj_long]
  rfl

theorem time_state :
    SmoothJetBound raw N (fun (s : Σ₁) y => (s.ε^3)⁻¹ • step none s.basic y) := by
  apply all_bits
  intro l
  apply (state_time_words (c := c) (i := i) (B := B) (J := J)
    (N := N) (k := k) (n := n) l).germ
  intro s
  filter_upwards [s.step_component none l] with y h
  change _ * step none s.basic y l = _
  rw [h,planeProj_time]
  rfl

theorem basic_trans (s : Σ₁) (a : Axis) :
    step (sideIndex a) s.basic =ᶠ[𝓝 s.raw] fun _ => 0 := by
  have h : ∀ᶠ y in 𝓝 s.raw, ∀ l, step (sideIndex a) s.basic y l = 0 :=
    eventually_all.mpr fun l => by
      simpa only [sideIndex,planeProj_trans,Commuted.D,map_zero] using
        s.step_component (sideIndex a) l
  exact h.mono fun _ hy => PiLp.ext hy

theorem observed_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.observed s.raw :=
  s.field_regular.comp s.raw s.travel_regular

theorem delta_derivative {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a ≤ n)
    (v : Index) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ •
      (step v s.observed y - step v s.basic y)) := by
  have h : SmoothJetBound raw (j+1) (fun (s : Σ₁) y => (s.ε^a)⁻¹ • s.delta y) :=
    difference hk (by omega) ha
  apply (h.diff v).germ
  intro s
  filter_upwards [diff_near s.observed_smooth,diff_near s.basic_smooth] with y ho hb
  exact (DFunLike.congr_fun (((ho.hasFDerivAt.sub hb.hasFDerivAt).const_smul
    ((s.ε^a)⁻¹)).fderiv) (Cartesian.e v)).symm

theorem observed_normal {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) y => s.ε⁻¹ • step normalIndex s.observed y) := by
  have h : SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^1)⁻¹ •
      (step normalIndex s.observed y - step normalIndex s.basic y)) :=
    delta_derivative hk hN hn normalIndex
  apply (h.add (shorter normal_state hN)).germ
  intro s
  filter_upwards with y
  rw [pow_one,← smul_add,sub_add_cancel]

theorem observed_time {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^3)⁻¹ • step none s.observed y) := by
  have h : SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^3)⁻¹ •
      (step none s.observed y - step none s.basic y)) := delta_derivative hk hN hn none
  apply (h.add (shorter time_state hN)).germ
  intro s
  filter_upwards with y
  rw [← smul_add,sub_add_cancel]

theorem observed_trans {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a ≤ n) (u : Axis) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ • step (sideIndex u) s.observed y) := by
  apply (delta_derivative (c := c) (i := i) (B := B) (J := J) hk hN ha (sideIndex u)).germ
  intro s
  filter_upwards [s.basic_trans u] with y h
  rw [h,sub_zero]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.state_local
#print axioms MHDFourCusp.MHD.General.Entry.Sample.step_component
#print axioms MHDFourCusp.MHD.General.Entry.Sample.normal_state
#print axioms MHDFourCusp.MHD.General.Entry.Sample.time_state
#print axioms MHDFourCusp.MHD.General.Entry.Sample.basic_trans
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.delta_derivative
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_normal
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_time
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_trans
