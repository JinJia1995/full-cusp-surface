import MHDFourCusp.GeneralEntranceCurve

/-!
# Uniform geometry on the original entrance cell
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
local notation (name := entryGeometry) "Σ₁" => Sample c i B J N k n

def reserve (B J : ℝ) := (trueCost B J)⁻¹/4

theorem reserve_pos (B : ℝ) (hJ : 1 < J) : 0 < reserve B J :=
  div_pos (inv_pos.mpr (true_positive hJ B)) (by norm_num)

structure Shape (s : Σ₁) : Prop where
  upper : s.thickness s.target ≤ 1
  floor : reserve B J*s.l^2 ≤ s.thickness s.target
  curve : reserve B J ≤ step normalIndex (step normalIndex s.thickness) s.target

theorem shape_at (s : Σ₁) (hk : 2 ≤ k) {δ L : ℝ} (hL : 0 ≤ L)
    (third : ∀ v : Σ₁,
      |step normalIndex (step normalIndex (step normalIndex v.thickness)) v.target| ≤ L)
    (hδ : 0 < δ) (hr : δ < s.ρ/2) (hl : |s.l| ≤ δ)
    (small : L*(2*δ) ≤ reserve B J)
    (short : s.t-s.u ≤ s.ε)
    (cap : trueCost B J*(s.ε^2+δ^2) ≤ 1)
    (center : trueCost B J*s.ε^2 ≤ (trueCost B J)⁻¹*δ^2/2) : s.Shape := by
  have hc := true_positive s.ready.inlet.cost.one B
  have hg := s.actual_gap hk
  have ht : s.ε*(s.t-s.u) ≤ s.ε^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left short s.pos.le
  have hx : s.l^2 ≤ δ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s.l) hl 2
  refine ⟨hg.2.trans ((mul_le_mul_of_nonneg_left (add_le_add ht hx) hc.le).trans cap),?_,
    s.curve hk hL third hδ hr hl small ((mul_le_mul_of_nonneg_left ht hc.le).trans center)⟩
  apply le_trans _ hg.1
  rw [div_eq_inv_mul _ (trueCost B J)]
  have hh : reserve B J ≤ (trueCost B J)⁻¹ := by
    unfold reserve
    exact div_le_self (inv_pos.mpr hc).le (by norm_num)
  exact mul_le_mul hh (le_add_of_nonneg_left (mul_pos s.pos s.remaining).le)
    (sq_nonneg _) (inv_pos.mpr hc).le

theorem uniform_shape (c : PlaneBounds) (i : Family) (B : ℝ) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 1 ≤ n) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ s : Sample c i B J N k n, s.ε = ε → s.t-s.u ≤ ε →
        δ < s.ρ/2 → |s.l| ≤ δ → s.Shape := by
  obtain ⟨L,hL,third⟩ := third_price c i B hJ hk hN hn
  have hc := true_positive hJ B
  have small : ∀ᶠ δ in 𝓝 (0:ℝ), L*(2*δ) < reserve B J ∧ trueCost B J*δ^2 < 1 :=
    ((show ContinuousAt (fun x => L*(2*x)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using reserve_pos B hJ)).and
      ((show ContinuousAt (fun x => trueCost B J*x^2) 0 by fun_prop).eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with δ hd d
  change 0 < δ at hd
  have charge : ∀ᶠ ε in 𝓝 (0:ℝ), trueCost B J*(ε^2+δ^2) < 1 ∧
      trueCost B J*ε^2 < (trueCost B J)⁻¹*δ^2/2 :=
    ((show ContinuousAt (fun x => trueCost B J*(x^2+δ^2)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using d.2)).and
      ((show ContinuousAt (fun x => trueCost B J*x^2) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using mul_pos (inv_pos.mpr hc) (pow_pos hd 2)))
  filter_upwards [charge.filter_mono nhdsWithin_le_nhds] with ε h
  rintro s rfl short hr hl
  exact s.shape_at (by omega) hL third hd hr hl d.1.le short h.1.le h.2.le

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.reserve_pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.shape_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.uniform_shape
