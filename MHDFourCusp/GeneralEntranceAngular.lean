import MHDFourCusp.GeneralEntrancePosition
import MHDFourCusp.TiltedJointEntryMatch

/-!
# Uniform angular spacing words and oscillation on the full parent face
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
local notation (name := entryAngular) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Axis)
open PressureWord.Top.Joint.Fiber (EntryWords transverse_oscillation)
open PressureWord.Top.Joint.EntryEnergy (angular_small)
open PressureWord.Top (Cell)

theorem angular_uniform (c : PlaneBounds) (i : Family) (B : ℝ) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 55 ≤ n) :
    ∃ L ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (s : Sample c i B J N k n), s.ε = ε →
      ∀ e : Eigen, EntryWords (s.chart e) s.target L (1*ε^53) := by
  obtain ⟨L,hL,d⟩ := uniform_bound
    (thickness_words (c := c) (i := i) (B := B) (j := 2) (show 2+1 ≤ k by omega)
      (show 2 ≤ N by omega) (show 1 ≤ n by omega) hJ (by omega))
  have ang (v : Axis) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      ∀ β : Word, β.length ≤ 2 → |PressureWord.jet β (step (sideIndex v) s.thickness) s.target| ≤ 1*ε^53 := by
    have h := cross_scaled (c := c) (i := i) (B := B) (j := 3) (a := 54)
      hk hN hn hJ (by omega) v
    obtain ⟨C,_,b⟩ := physical_scale (f := fun (s : Sample c i B J N k n) => s.cross v)
      (fun s => pow_pos s.pos 54) h
    filter_upwards [eventually_small C zero_lt_one] with ε small
    rintro s rfl β hβ
    have eq : step (sideIndex v) s.thickness =ᶠ[𝓝 s.target] step normalIndex (s.cross v) :=
      PressureWord.swap (s.atlas_smooth (by omega)) _ _
    rw [(jet_congr eq β).self_of_nhds,← Real.norm_eq_abs]
    refine (b s (normalIndex :: β) (by rw [List.length_cons]; omega)).trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right small (pow_pos s.pos 53).le
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_all.mpr ang] with ε ha
  exact fun s hs e => ⟨fun β hβ => by rw [← Real.norm_eq_abs]; exact d s β hβ,
    fun v β hβ => ha v s hs β hβ⟩

theorem angular_face (c : PlaneBounds) (i : Family) (B : ℝ) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 55 ≤ n) :
    ∃ L ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (s : Sample c i B J N k n), s.ε = ε →
      ∀ (e : Eigen) {δ : ℝ} (hd : 0 < δ), δ < s.ρ/2 →
      let b := s.face hd
      let f := s.chart e
      (∀ z ∈ Icc b.lo b.hi, EntryWords f (PressureEnergy.event b.start z) L (1*ε^53)) ∧
      ∀ y z : Cell b, y.val 0 = z.val 0 →
        |f.J (PressureEnergy.event b.start y) - f.J (PressureEnergy.event b.start z)| ≤ 1*ε^52 := by
  obtain ⟨L,hL,h⟩ := angular_uniform c i B hJ hk hN hn
  refine ⟨L,hL,?_⟩
  filter_upwards [h,angular_small] with ε ok small
  rintro s rfl e δ hd hr b f
  have a (z) (hz : z ∈ Icc b.lo b.hi) :
      EntryWords f (PressureEnergy.event b.start z) L (1*s.ε^53) := by
    rw [s.face_target hd hr z hz]
    exact ok (s.onFace hd hr z hz) rfl e
  have width (j : Axis) : b.hi j.succ - b.lo j.succ ≤ 2*Real.pi := by
    change CartesianEnergy.top δ j.succ - CartesianEnergy.bottom δ j.succ ≤ _
    rw [CartesianEnergy.bottom_y,CartesianEnergy.top_y,sub_zero]
  have smooth (z) (hz : z ∈ Icc b.lo b.hi) :
      DifferentiableAt ℝ f.J (PressureEnergy.event b.start z) := by
    rw [s.face_target hd hr z hz]
    exact (PressureWord.step_smooth ((s.onFace hd hr z hz).atlas_smooth (by omega))
      normalIndex).differentiableAt (by simp)
  exact ⟨a,fun y z eq => (transverse_oscillation (f := f.J) (s := b.start) width smooth
    (fun x hx j => (a x hx).angles j [] (by decide)) y z eq).trans small.1⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.angular_uniform
#print axioms MHDFourCusp.MHD.General.Entry.Sample.angular_face
