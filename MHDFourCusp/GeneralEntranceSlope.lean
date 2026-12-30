import MHDFourCusp.GeneralEntranceCalculus

/-!
# The spacing and both transverse slopes of the physical chart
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
local notation (name := entrySlope) "Σ₁" => Sample c i B J N k n

open PressureRows (Axis)
def density (s : Σ₁) (y : Point) := (s.divisor y)⁻¹ * s.gap y
def thickness (s : Σ₁) := step normalIndex s.atlas
def cross (s : Σ₁) (a : Axis) := step (sideIndex a) s.atlas
def drift (s : Σ₁) (a : Axis) := step (sideIndex a) s.resolved

theorem axis_long (s : Σ₁) : step normalIndex s.position =ᶠ[𝓝 s.raw] s.gap := by
  simpa only [planeProj_long] using proj_step s.local_ray (some 0)

theorem axis_trans (s : Σ₁) (a : Axis) :
    step (sideIndex a) s.position =ᶠ[𝓝 s.raw] fun _ => 0 := by
  simpa only [planeProj_trans,Commuted.D,Function.comp_def,map_zero] using
    proj_step s.local_ray (some a.succ)

theorem density_eq (s : Σ₁) (h₂ : 2 ≤ k) :
    s.thickness =ᶠ[𝓝 s.target] s.density ∘ s.returnMap := by
  refine (jet_congr (s.atlas_eq h₂) [normalIndex]).trans ?_
  refine (s.returning_label s.position_local.self_of_nhds).trans ?_
  filter_upwards [s.returning s.axis_long] with y h
  simp only [Function.comp_apply,density,h,smul_eq_mul]

theorem cross_eq (s : Σ₁) (h₂ : 2 ≤ k) (a : Axis) :
    s.cross a =ᶠ[𝓝 s.target]
      (fun y => -step (sideIndex a) s.signal y * s.density y) ∘ s.returnMap := by
  refine (jet_congr (s.atlas_eq h₂) [sideIndex a]).trans ?_
  refine (s.returning_derivative s.position_local.self_of_nhds (sideIndex a)).trans ?_
  filter_upwards [s.returning s.axis_long,s.returning (s.axis_trans a)] with y h v
  have e : PressureRows.label (Cartesian.e (sideIndex a)) = 0 := PressureRows.label_y a
  simp only [Function.comp_apply,density,h,v,smul_eq_mul,correction,e,zero_sub,mul_assoc,zero_add]

theorem density_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) : SmoothJetBound raw j (density : Σ₁ → Point → ℝ) := by
  have h : SmoothJetBound raw j (divisor : Σ₁ → Point → ℝ) :=
    (signal_words hk (by omega) hn).diff normalIndex
  exact (h.inv (one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans hJ)))
    divisor_range).smul (shorter spacing_words hN)

theorem thickness_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (thickness : Σ₁ → Point → ℝ) :=
  (transfer (by omega) (by omega) hn hJ (by omega) (density_words hk hN hn hJ)).germ
    (fun s => s.density_eq h₂)

theorem cross_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (a : Axis) :
    SmoothJetBound target j (fun s : Σ₁ => s.cross a) := by
  have p : SmoothJetBound raw (j+1) (signal : Σ₁ → Point → ℝ) :=
    signal_words hk (by omega) hn
  have v := (p.diff (sideIndex a)).neg.smul (density_words hk hN hn hJ)
  exact (transfer (by omega) (by omega) hn hJ (by omega) v).germ
    (fun s => s.cross_eq h₂ a)

theorem drift_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (a : Axis) :
    SmoothJetBound target j (fun s : Σ₁ => s.drift a) :=
  (resolved_words hk (by omega) hn hJ h₂).diff (sideIndex a)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.axis_long
#print axioms MHDFourCusp.MHD.General.Entry.Sample.axis_trans
#print axioms MHDFourCusp.MHD.General.Entry.Sample.density_eq
#print axioms MHDFourCusp.MHD.General.Entry.Sample.cross_eq
#print axioms MHDFourCusp.MHD.General.Entry.Sample.density_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.thickness_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.cross_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.drift_words
