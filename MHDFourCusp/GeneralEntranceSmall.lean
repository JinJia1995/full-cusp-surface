import MHDFourCusp.GeneralEntranceDirections

/-!
# Full transverse smallness through every controlled order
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
local notation (name := entrySmall) "Σ₁" => Sample c i B J N k n

open PressureRows (Axis)

theorem read_derivative (s : Σ₁) (v : Index) :
    step v s.signal =ᶠ[𝓝 s.raw] fun y => s.read (step v s.observed y) := by
  filter_upwards [diff_near s.observed_smooth] with y hy
  exact DFunLike.congr_fun
    (s.read.hasFDerivAt.comp y (hy.hasFDerivAt.sub_const s.z)).fderiv (Cartesian.e v)

theorem small_read {a j : ℕ} {v : Index}
    (h : SmoothJetBound raw j (fun (s : Σ₁) y =>
      (s.ε^(a+1))⁻¹ • step v s.observed y)) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ * step v s.signal y) := by
  apply ((gauge_words j).smul (h.linear (coord p))).germ
  intro s
  filter_upwards [s.read_derivative v] with y hy
  rw [hy,s.read_eq,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ,mul_inv]
  ring

theorem signal_time {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^2)⁻¹ * step none s.signal y) :=
  small_read (observed_time hk hN hn)

theorem signal_side {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n) (u : Axis) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ * step (sideIndex u) s.signal y) :=
  small_read (observed_trans hk hN ha u)

theorem cross_scaled {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (u : Axis) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^a)⁻¹ * s.cross u y) := by
  have w : SmoothJetBound raw j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ * step (sideIndex u) s.signal y) := signal_side hk hN ha u
  have b := w.neg.smul (density_words hk hN (by omega) hJ)
  apply (transfer (by omega) (by omega) (by omega) hJ (by omega) b).germ
  intro s
  filter_upwards [s.cross_eq h₂ u] with y h
  simp only [h,Function.comp_apply,smul_eq_mul,neg_mul,mul_neg,mul_assoc]

theorem divisor_inv {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n) (hJ : 1 < J) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.divisor y)⁻¹) := by
  have h : SmoothJetBound raw j (divisor : Σ₁ → Point → ℝ) :=
    (signal_words hk (by omega) hn).diff normalIndex
  exact h.inv (one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans hJ))) divisor_range

theorem shift_side {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (u : Axis) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ * s.correction (sideIndex u) y) := by
  have w : SmoothJetBound raw j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ * step (sideIndex u) s.signal y) := signal_side hk hN ha u
  apply (w.neg.smul (divisor_inv hk hN (by omega) hJ)).germ
  intro s
  have e : PressureRows.label (Cartesian.e (sideIndex u)) = 0 := PressureRows.label_y u
  filter_upwards with y
  simp only [correction,e,zero_sub,smul_eq_mul,mul_neg,neg_mul,mul_assoc]

theorem drift_formula (s : Σ₁) (h₂ : 2 ≤ k) (u : Axis) :
    s.drift u =ᶠ[𝓝 s.target] (fun y => step (sideIndex u) s.observed y +
      s.correction (sideIndex u) y • step normalIndex s.observed y) ∘ s.returnMap :=
  (jet_congr (s.resolved_eq h₂) [sideIndex u]).trans
    (s.returning_derivative s.observed_smooth _)

theorem drift_scaled {j a : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (u : Axis) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^(a+1))⁻¹ • s.drift u y) := by
  have w : SmoothJetBound raw j (fun (s : Σ₁) y =>
      (s.ε^(a+1))⁻¹ • step (sideIndex u) s.observed y) := observed_trans hk hN ha u
  have b := w.add ((shift_side hk hN ha hJ u).smul (observed_normal hk hN (by omega)))
  apply (transfer (by omega) (by omega) (by omega) hJ (by omega) b).germ
  intro s
  filter_upwards [s.drift_formula h₂ u] with y h
  simp only [h,Function.comp_apply,smul_add,smul_smul,pow_succ,mul_inv]
  rw [mul_right_comm]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.read_derivative
#print axioms MHDFourCusp.MHD.General.Entry.Sample.small_read
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_time
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_side
#print axioms MHDFourCusp.MHD.General.Entry.Sample.cross_scaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.divisor_inv
#print axioms MHDFourCusp.MHD.General.Entry.Sample.shift_side
#print axioms MHDFourCusp.MHD.General.Entry.Sample.drift_formula
#print axioms MHDFourCusp.MHD.General.Entry.Sample.drift_scaled
