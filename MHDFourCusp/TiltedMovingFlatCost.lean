import MHDFourCusp.TiltedMovingFlatBound
import MHDFourCusp.TiltedMovingBulk
import MHDFourCusp.TiltedMovingJets
import MHDFourCusp.TiltedCollarSpectrum
import MHDFourCusp.TiltedContactSpeed

/-!
# Uniform coefficients of the longitudinal position differential

Use the full pair of state and tilt, pulled back along each supporting
trial from the same physical entrance. A ball about the fixed calibrated
spectrum controls all reduced coefficients at each fixed amplitude.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 7900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab)
open Collar (fixedEigen spectralBall)
open scoped ContDiff

variable {ε t₀ κ c k A r B R H : ℝ} {q₀ : Chart} {a b : Strip.Point 2}
    {i : Family} {w : Budget} {T : Angles → ℝ} {Y : Angles → Point}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}

theorem Budget.near_arguments (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ v ∈ below T (a 0) (b 0),
        dist (pressureArgs (h.field v)) (MHD.rest,0) ≤ (1+M)*ε := by
  have hb := w.hB
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), (w.B₀+2)*2*ε^49 < 1 :=
    (show ContinuousAt (fun e : ℝ => (w.B₀+2)*2*e^49) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    w.packed_bound i] with ε he short bound
  intro ξ u q₀ a b t₀ κ c k A T Y h started src init v hv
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
  have start : dist (pressureArgs (state d.q p₀)) (MHD.rest,0) ≤ M*ε := by
    rw [incoming]
    exact init y
  rw [add_mul,one_mul]
  refine (dist_triangle _ (pressureArgs (state d.q p₀)) _).trans (add_le_add ?_ start)
  exact (pressureArgs_dist _ _).trans (by rwa [dist_eq_norm])

def rowDomain (B R : ℝ) : Set Q :=
  Metric.closedBall (0:Q) B ∩ pressureArgs ⁻¹' spectralBall R

theorem row_cost (i : Family) (ε B : ℝ) (s : Collar.Spectrum R H) :
    ∃ L, Products.Derivatives (rowDomain B R) 10 L (Lifted.row ((fixedEigen i).scaled ε)) := by
  have c : Continuous pressureArgs :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have compact : IsCompact (rowDomain B R) :=
    (isCompact_closedBall _ _).inter_right ((Collar.spectralBall_compact R).isClosed.preimage c)
  refine Products.finite_cost compact ?_ _
  intro z hz
  obtain ⟨_,speed,vector⟩ := s.spec i (pressureArgs z) hz.2
  exact Lifted.row_smooth (symbol_regular (s.ambient _ hz.2) speed
    (vector.const_smul ε))


namespace CenteredPencil
variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem position_cost {L : ℝ} (started : 0 < t₀)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (g : Continuous T)
    (sm : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field v)
    (bound : ∀ v ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 12 →
      ‖iteratedFDeriv ℝ j h.field v‖ ≤ B)
    (range : ∀ v ∈ below T (a 0) (b 0), pressureArgs (h.field v) ∈ spectralBall R)
    (cost : Products.Derivatives (rowDomain B R) 10 L (Lifted.row q₀.e)) :
    ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ 11 h.position v ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 11 →
        ‖iteratedFDeriv ℝ j h.position v‖ ≤ (Nat.factorial 10:ℝ)*L*(max 1 B)^10 := by
  let U := below T (a 0) (b 0)
  have op : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((Roof.open_slab _ _).preimage continuous_snd))
  have ok (v) (hv : v ∈ U) : h.field v ∈ rowDomain B R := by
    refine ⟨Metric.mem_closedBall.mpr ?_,range _ hv⟩
    rw [dist_zero_right,← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := h.field) (x := v)]
    exact bound _ hv 0 (by decide)
  have f (v) (hv : v ∈ U) : ContDiffAt ℝ 10 h.field v :=
    (sm v hv).of_le (by decide)
  have r (v) (hv : v ∈ U) : ContDiffAt ℝ 10 (Lifted.row q₀.e) (h.field v) :=
    (cost.smooth _ (ok _ hv)).of_le (by decide)
  have step (v) (hv : v ∈ U) := h.position_deriv started lo up g hv
  have reg : ContDiffOn ℝ (10+1) h.position U := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen op).mpr ⟨?_,by simp,?_⟩
    · exact fun v hv => (step _ hv).differentiableAt.differentiableWithinAt
    · have smooth : ContDiffOn ℝ 10 (Lifted.row q₀.e ∘ h.field) U :=
        fun v hv => ((r _ hv).comp v (f _ hv)).contDiffWithinAt
      exact smooth.congr fun v hv => (step v hv).fderiv
  intro v hv
  refine ⟨(reg v hv).contDiffAt (op.mem_nhds hv),?_⟩
  have germ : fderiv ℝ h.position =ᶠ[𝓝 v] Lifted.row q₀.e ∘ h.field := by
    filter_upwards [op.mem_nhds hv] with y hy
    exact (step _ hy).fderiv
  intro j hj top
  cases j with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,Roof.deriv_germ germ]
    exact Roof.local_cost (N := 10) (f _ hv) (r _ hv) cost.pos (le_max_left 1 B)
      (cost.bound _ (ok _ hv))
      (fun j _ hj => (bound v hv j (by omega)).trans (le_max_right 1 B)) n (by omega)

theorem attach_position (started : 0 < t₀) (z : Angles) :
    Roof.attach T h.position (0,z,h.label z) = PressureRows.label (Y z) := by
  rw [Roof.attach,if_neg (lt_irrefl _)]
  exact h.terminal_position started z

theorem attach_field (z : Angles) :
    Roof.attach T h.field (0,z,h.label z) = h.terminalState z := by
  rw [Roof.attach,if_neg (lt_irrefl _)]
  rfl

end CenteredPencil
#print axioms Budget.near_arguments
#print axioms row_cost
#print axioms CenteredPencil.position_cost
#print axioms CenteredPencil.attach_position
#print axioms CenteredPencil.attach_field
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

