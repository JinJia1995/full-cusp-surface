import MHDFourCusp.GeneralEntranceUniformWords

/-!
# A curvature lower bound from a central value and the two flanks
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


/-- A third derivative bound propagates positive average curvature across
the interval. The centre need not be a critical point. -/
theorem bend_of_values {f g h k : ℝ → ℝ} {r c L : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hL : 0 ≤ L) (small : L*(2*r) ≤ c/4)
    (diff : ∀ x ∈ Icc (-r) r, HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧
      HasDerivAt h (k x) x ∧ |k x| ≤ L)
    (left : c*r^2 ≤ f (-r)) (right : c*r^2 ≤ f r) (mid : f 0 ≤ c*r^2/2) :
    ∀ x ∈ Icc (-r) r, c/4 ≤ h x := by
  have h₁ := neg_neg_of_pos hr
  have hl : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc le_rfl hr.le
  have hu : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc h₁.le le_rfl
  have cf : ContinuousOn f (Icc (-r) r) :=
    fun x hx => (diff x hx).1.continuousAt.continuousWithinAt
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g h₁ (cf.mono hl)
    (fun x hx => (diff _ (hl (Ioo_subset_Icc_self hx))).1)
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope f g hr (cf.mono hu)
    (fun x hx => (diff _ (hu (Ioo_subset_Icc_self hx))).1)
  have ab : a < b := ha.2.trans hb.1
  have sub : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha.1.le hb.2.le
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope g h ab
    (fun x hx => (diff _ (sub hx)).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (diff _ (sub (Ioo_subset_Icc_self hx))).2.1)
  have m : c*r ≤ g b - g a := by
    rw [ea,eb,sub_zero,zero_sub,neg_neg,← sub_div,le_div_iff₀ hr]
    linarith only [mid,left,right]
  have zc : c/2 ≤ h z := by
    rw [ez,le_div_iff₀ (sub_pos.mpr ab)]
    linarith only [m,mul_le_mul_of_nonneg_left ha.1.le hc.le,
      mul_le_mul_of_nonneg_left hb.2.le hc.le]
  have zz := sub (Ioo_subset_Icc_self hz)
  intro x hx
  have lip := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (diff y hy).2.2.1.hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact (diff y hy).2.2.2) hx zz
  simp only [Real.norm_eq_abs] at lip
  have width : |z-x| ≤ 2*r := abs_le.mpr
    ⟨by linarith only [zz.1,hx.2],by linarith only [zz.2,hx.1]⟩
  have hh := (le_abs_self _).trans (lip.trans ((mul_le_mul_of_nonneg_left width hL).trans small))
  linarith only [zc,hh]

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.bend_of_values
