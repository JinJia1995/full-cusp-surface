import MHDFourCusp.GeneralPencilFrame
import MHDFourCusp.TiltedContactSpeed

/-!
# Physical speeds along the actual centered rays
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart D db)
open Divergence (dt)
open Collar (Spectrum fixedEigen common_spectrum entranceCost)
open MaterialShrink (normalUnits)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {i : Family} {t₀ ε s : ℝ} {w : Budget} {g : Icc a b → ℝ}

private theorem Trial.entry_residual_at (d : Trial u q₀ t₀ i ε g w) (he : 0 < ε) (y : Icc a b) :
    ‖(state d.q (d.F (atLabel 0 y))).2.2‖ ≤ w.B₀*ε := by
  let z := state d.q (d.F (atLabel 0 y))
  let v := normalUnits ε z
  have init : ‖v‖ ≤ w.B₀ := d.jets y [] (by simp)
  have cost : ‖ε⁻¹ • z.2.2‖ ≤ w.B₀ :=
    (norm_snd_le v.2).trans ((norm_snd_le v).trans init)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div] at cost
  exact (div_le_iff₀ he).mp cost

/-- This bound is for D_t Φ itself, before passing to the contact where
the correction J σ vanishes. -/
theorem Budget.line_at (w : Budget) (i : Family) {r : ℝ} (hr : 0 < r) {H : ℝ} (hH : 0 < H) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ c k A : ℝ} {g : Icc a b → ℝ}
        (d : Trial u q₀ t₀ i ε g w) {m : ℝ → ℝ} {G : Icc a b → ℝ},
        ∀ {e : PressureRows.Eigen} {U : State}, BranchBounds e U r H →
        Source u q₀ t₀ ε c k A a b → q₀.e = e.scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U,0) ≤ r/2) →
        LastSpacing i ε 0 d.T (fun t (y : Icc a b) => d.q.J (d.F (atLabel t y))) m G →
        ∀ y, G y = 0 → ∀ s ∈ Ico 0 d.T, |D dt d.q.Φ (d.F (atLabel s y))| ≤ C := by
  have hB := w.hB
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), (w.B₀+2)*(51/49)*ε^49 < 1 :=
    (show ContinuousAt (fun e : ℝ => (w.B₀+2)*(51/49)*e^49) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε + r/2 < r :=
    (show ContinuousAt (fun e : ℝ => e + r/2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp only [zero_add]; exact half_lt_self hr)
  have floor : ∀ᶠ ε in 𝓝 (0:ℝ), fastFactor i*(51/49)*ε^51 < 1 :=
    (show ContinuousAt (fun e : ℝ => fastFactor i*(51/49)*e^51) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  refine ⟨entranceCost H (w.B₀+1),by unfold entranceCost; positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds,floor.filter_mono nhdsWithin_le_nhds,
    w.packed_bound i] with ε he short ball stop bound
  intro P u q₀ a b t₀ c k A g d m G e U spec src row init last y zero s hs
  have dt' : d.T ≤ (51/49)*ε^50 := by simpa using last.duration
  have b : (w.B₀+2)*s ≤ ε := by
    have aux := mul_le_mul_of_nonneg_left (hs.2.le.trans dt') (show 0 ≤ w.B₀+2 by positivity)
    linarith only [aux,mul_lt_mul_of_pos_right short he.1]
  let p := d.F (atLabel s y)
  let p₀ := d.F (atLabel 0 y)
  have move : ‖state d.q p - state d.q p₀‖ ≤ ε :=
    (d.packed_move hs y (fun v hv => bound d v hv y [none] (by simp))).trans b
  have room : dist (d.q.args p) (U,0) ≤ r := by
    apply (dist_triangle _ (d.q.args p₀) _).trans
    have incoming : d.q.args p₀ = q₀.args (atLabel t₀ y) :=
      d.source_args y (src.smooth y) (src.field y)
    have start : dist (d.q.args p₀) (U,0) ≤ r/2 := by rw [incoming]; exact init y
    exact (add_le_add ((Collar.args_by_state d.q p p₀).trans move) start).trans ball.le
  have cap : d.q.J p ≤ 1 := by
    have bound' := (last.cone s hs y).2
    rw [zero,sub_zero] at bound'
    refine bound'.trans ?_
    have ht := mul_le_mul_of_nonneg_left
      ((sub_le_self d.T hs.1).trans dt') (mul_pos (fastFactor_pos i) he.1).le
    linarith only [ht,stop]
  have residual : ‖(state d.q p).2.2‖ ≤ (w.B₀+1)*ε := by
    let δ := state d.q p - state d.q p₀
    have change' : ‖(state d.q p).2.2 - (state d.q p₀).2.2‖ ≤ ε :=
      (norm_snd_le δ.2).trans ((norm_snd_le δ).trans move)
    have init' : ‖(state d.q p₀).2.2‖ ≤ w.B₀*ε := d.entry_residual_at he.1 y
    linarith only [(norm_sub_norm_le _ _).trans change',init']
  have valid := (d.data s hs y).1.valid
  have eq := d.row.trans row
  exact spec.time_cost he.1 eq valid cap (Metric.mem_closedBall.mpr room) residual

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.line_at
