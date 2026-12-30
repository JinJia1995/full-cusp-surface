import MHDFourCusp.GeneralPencilLine
import MHDFourCusp.TiltedContactMotion

/-!
# Small displacement of the anchor in a nonconstant spectral family
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart D label)
open Divergence (dt)
open Collar (fixedEigen)

theorem Budget.anchor_at (w : Budget) (i : Family) {r : ℝ} (hr : 0 < r) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      ∀ {e : PressureRows.Eigen} {U : State}, BranchBounds e U r H →
      Source u q₀ t₀ ε c k A a b → q₀.e = e.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U,0) ≤ r/2) →
      ∀ z, |(h.center z).val 0| ≤ ε^25 ∧
        |label (Y z) - q₀.Φ (atLabel t₀ (h.center z))| ≤ ε^49 := by
  obtain ⟨C,hC,rate⟩ := w.line_at i hr hH
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), fastFactor i*(51/49)*ε < w.d :=
    (show ContinuousAt (fun e : ℝ => fastFactor i*(51/49)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using w.hd)
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), C*(51/49)*ε < 1 :=
    (show ContinuousAt (fun e : ℝ => C*(51/49)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [rate,Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds,
    short.filter_mono nhdsWithin_le_nhds] with ε speed he fee cost
  intro P u q₀ a b t₀ κ c k A T Y h e U spec src row init z
  let d := h.trial z
  let y := h.center z
  have last := h.trial_last z
  have he₀ := he.1
  constructor
  · have floor := last.zero_label d.pos he.1 (h.zero z) (d.floor y)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ w.hd
    refine floor.trans ?_
    linarith only [mul_lt_mul_of_pos_right fee (pow_pos he.1 50)]
  have v := speed d spec src row init last y (h.zero z)
  have unit : History.speed κ (h.p z) (offset z y) = 1 :=
    center_speed (h.phase z) y (fun _ => rfl)
  have ht : d.T ≤ (51/49)*ε^50 := by simpa only [sub_zero] using last.duration
  apply le_of_tendsto ((h.position_limit z).sub_const _).abs
  filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
  refine (d.unit_move unit v hs).trans ?_
  have time := mul_le_mul_of_nonneg_left (hs.2.le.trans ht) hC.le
  linarith only [time,mul_lt_mul_of_pos_right cost (pow_pos he.1 49)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.anchor_at
