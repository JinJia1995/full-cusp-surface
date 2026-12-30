import MHDFourCusp.TiltedContactSpeed
import MHDFourCusp.TiltedRestart27UniformSlots
import MHDFourCusp.TiltedRestart27Unwind

/-!
# Physical regularity along a supporting pencil at a fixed time gap

The gap may be chosen after the amplitude. Time and spatial words
up to order twelve are estimated on the same physical solution, at
the point corresponding to the pressure label used in the inversion.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem Ball)
open History (speed)
open FullCover (Angles)
open scoped ContDiff

theorem Budget.live_range (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let d := h.trial z
      ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b,
        dist (d.q.U (d.F (atLabel s y))) MHD.rest ≤ (1+M)*ε := by
  have hb := w.hB
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), (w.B₀+2)*2*ε^49 < 1 :=
    (show ContinuousAt (fun e : ℝ => (w.B₀+2)*2*e^49) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    w.packed_bound i] with ε he short bound
  intro ξ u q₀ a b t₀ κ c k A T Y h src init z d s hs y
  have limit : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have b : (w.B₀+2)*s ≤ ε := by
    have aux := mul_le_mul_of_nonneg_left (hs.2.le.trans limit) (show 0 ≤ w.B₀+2 by positivity)
    linarith only [aux,mul_lt_mul_of_pos_right short he.1]
  let p := d.F (atLabel s y)
  let p₀ := d.F (atLabel 0 y)
  have move : ‖state d.q p - state d.q p₀‖ ≤ ε :=
    (d.packed_move hs y (fun v hv => bound d v hv y [none] (by simp))).trans b
  have incoming : d.q.args p₀ = q₀.args (atLabel t₀ y) :=
    d.source_args y (src.smooth y) (src.field y)
  have start : dist (d.q.args p₀) (MHD.rest,0) ≤ M*ε := by rw [incoming]; exact init y
  have range := (dist_triangle (d.q.args p) (d.q.args p₀) (MHD.rest,0)).trans
    (add_le_add ((Collar.args_by_state d.q p p₀).trans move) start)
  rw [add_mul,one_mul]
  exact (le_max_left _ _).trans range

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.live_range
