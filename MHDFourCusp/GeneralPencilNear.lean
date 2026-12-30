import MHDFourCusp.TiltedMovingFlatCost
import MHDFourCusp.GeneralPencilBounds

/-!
# The moving pressure arguments stay close to their actual initial center
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab)
open PressureRows (Eigen)
open scoped ContDiff

variable {ε t₀ κ c k A r B R H : ℝ} {q₀ : Chart} {a b : Strip.Point 2}
    {i : Family} {w : Budget} {T : Angles → ℝ} {Y : Angles → Point}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}

theorem Budget.near_arguments_at (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      ∀ {U₀ : State}, 0 < t₀ → Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ M*ε) →
      ∀ v ∈ below T (a 0) (b 0),
        dist (pressureArgs (h.field v)) (U₀,0) ≤ (1+M)*ε := by
  have hb := w.hB
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), (w.B₀+2)*2*ε^49 < 1 :=
    (show ContinuousAt (fun e : ℝ => (w.B₀+2)*2*e^49) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    w.packed_bound i] with ε he short bound
  intro ξ u q₀ a b t₀ κ c k A T Y h U₀ started src init v hv
  let z := v.2.1
  let d := h.trial z
  let y : Icc a b := ⟨_,normalLabel_mem (h.center z) (Ioo_subset_Icc_self hv.2.2)⟩
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j := h.phase z j
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq (h.trial_time z).symm⟩
  have limit : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have cap : (w.B₀+2)*v.1 ≤ ε := by
    have aux := mul_le_mul_of_nonneg_left (hs.2.le.trans limit) (show 0 ≤ w.B₀+2 by positivity)
    linarith only [aux,mul_lt_mul_of_pos_right short he.1]
  let p₀ := d.F (atLabel 0 y)
  have move : ‖h.field v - state d.q p₀‖ ≤ ε := by
    have read : h.field v = state d.q (d.F (atLabel v.1 y)) :=
      congrArg Prod.snd (h.joint_read started z phase hs)
    rw [read]
    exact (d.packed_move hs y (fun s ht => bound d s ht y [none] (by simp))).trans cap
  have incoming : pressureArgs (state d.q p₀) = q₀.args (atLabel t₀ y) :=
    d.source_args y (src.smooth y) (src.field y)
  have start : dist (pressureArgs (state d.q p₀)) (U₀,0) ≤ M*ε := by
    rw [incoming]
    exact init y
  rw [add_mul,one_mul]
  refine (dist_triangle _ (pressureArgs (state d.q p₀)) _).trans (add_le_add ?_ start)
  exact (pressureArgs_dist _ _).trans (by rwa [dist_eq_norm])

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.near_arguments_at
