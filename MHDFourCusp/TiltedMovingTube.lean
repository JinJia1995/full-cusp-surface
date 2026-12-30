import MHDFourCusp.TiltedMovingAbsolute
import MHDFourCusp.TiltedMovingPhysical
import MHDFourCusp.TiltedContactProfile

/-!
# The Cartesian tube of every minimizer of the given pressure line

The needed bound on the incoming physical column follows from the
trial's own order-zero normalized estimate and its agreement with the
measured entry. In particular, no extra order condition on the
perturbation is needed to get the two-sided gradient bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart db D)
open MaterialShrink (normalUnits)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.entry_column (w : Budget) (i : Family) (M : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart} {t₀ c k K : ℝ}
        {a b : Strip.Point 2} {g : Icc a b → ℝ} (_d : Trial u q₀ t₀ i ε g w),
        Source u q₀ t₀ ε c k K a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        ∀ y : Icc a b, ‖D db q₀.U (atLabel t₀ y)‖ ≤ C*ε := by
  obtain ⟨r,H,spec⟩ := Collar.common_spectrum
  have cont : ContinuousOn (fixedEigen i).vector (Collar.spectralBall r) :=
    fun v hv => (spec.spec i v hv).2.2.continuousAt.continuousWithinAt
  obtain ⟨D₀,coeff⟩ := (Collar.spectralBall_compact r).exists_bound_of_continuousOn cont
  have small : ∀ᶠ ε : ℝ in 𝓝 0, M * ε < r :=
    (show ContinuousAt (fun x : ℝ => M*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using spec.pos)
  refine ⟨max 0 D₀ + w.B₀,add_nonneg (le_max_left _ _) w.hB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he fee
  intro P u q₀ t₀ c k K a b g d src row initial y
  let z := d.F (atLabel 0 y)
  let f := state d.q z
  have sm : Smooth d.q z := (d.data 0 ⟨le_rfl,d.pos⟩ y).1
  have meet : d.q.graph z = q₀.graph (atLabel t₀ y) := by
    simp only [z,d.clock,zero_mul,add_zero,Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph z)] q₀.u :=
    (d.data 0 ⟨le_rfl,d.pos⟩ y).2.2.2.2.2.trans (by rw [meet]; exact (src.field y).symm)
  have same : D db d.q.U z = D db q₀.U (atLabel t₀ y) := by
    rw [← (cartesian_gradient sm).1,← (cartesian_gradient (src.smooth y)).1]
    unfold D
    rw [agree.fderiv_eq (𝕜 := ℝ),meet]
    have j : d.q.J z = q₀.J (atLabel t₀ y) := by
      simp only [z,d.clock,zero_mul,add_zero]
      exact (d.source_germ y (src.smooth y) (src.field y)).self_of_nhds
    rw [j]
  have mem : d.q.args z ∈ Collar.spectralBall r := by
    rw [show d.q.args z = _ from d.source_args y (src.smooth y) (src.field y)]
    exact spec.contains (Metric.mem_closedBall.mpr ((initial y).trans fee.le))
  have normal : ‖d.q.e.vector (d.q.args z)‖ ≤ max 0 D₀ * ε := by
    rw [d.row,row]
    change ‖ε • (fixedEigen i).vector (d.q.args z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ((coeff _ mem).trans (le_max_right _ _)) he.1.le
  have hv : ‖d.q.V z‖ ≤ w.B₀*ε := by
    let v := normalUnits ε f
    have init : ‖v‖ ≤ w.B₀ := d.jets y [] (by simp)
    have cost : ‖ε⁻¹ • d.q.V z‖ ≤ w.B₀ :=
      (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans init))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he.1),inv_mul_eq_div] at cost
    exact (div_le_iff₀ he.1).mp cost
  have pos := sm.valid.positive
  have eq : D db d.q.U z = d.q.e.vector (d.q.args z) + d.q.J z • d.q.V z :=
    (Chart.F_eq pos.ne').symm
  rw [← same,eq,add_mul]
  refine (norm_add_le _ _).trans (add_le_add normal ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_of_le_one_left (norm_nonneg _) (d.cap y)).trans hv


theorem Budget.cartesian (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
        0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
        Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        ∀ z t, t ∈ Ico t₀ (t₀+T z) → ∀ m, Tube.Minimizes (h.spacingAt z t) r m →
        let X := h.longitudeAt z t
        let J := h.spacingAt z t
        let η := ε*(t₀+T z-t)
        let L := Tube.lower (tubeLow i k)
        let U := _root_.MHDFourCusp.Tube.upper (tubeLow i k) (tubeHigh i w)
        (∀ a ∈ Tube.Labels r,
          L*(η+(a-m)^2) ≤ J a ∧ J a ≤ U*(η+(a-m)^2) ∧
          L/3*|a-m|^3 + L*η*|a-m| ≤ |X a-X m| ∧
          |X a-X m| ≤ U/3*|a-m|^3 + U*η*|a-m|) ∧
        ∀ x, |x-X m| < Tube.radius (tubeLow i k) r →
          let scale := η+|x-X m|^((2:ℝ)/3)
          event t x z ∈ u.dom ∧
          l*ε/scale ≤ ‖D db u.sol (event t x z)‖ ∧ ‖D db u.sol (event t x z)‖ ≤ H*ε/scale := by
  obtain ⟨C,hC,initial⟩ := w.entry_column i M
  obtain ⟨l,H,hl,hH,grad⟩ := w.gradient i hk hC
  refine ⟨l,H,hl,hH,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,initial,grad,w.normal_slices i hk,
    Terminal.EntranceCell.slice_small w i hk] with ε he col measure slices radius
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right src row init z t ht m hm X J η L U
  let d := h.trial z
  let y := h.center z
  let s := t-t₀
  have hs : s ∈ Ico 0 d.T := ⟨sub_nonneg.mpr ht.1,by
    rw [show d.T = T z from h.trial_time z]
    unfold s
    rw [sub_lt_iff_lt_add,add_comm]; exact ht.2⟩
  have dt : d.T - s = t₀+T z-t := by
    rw [show d.T = T z from h.trial_time z]; unfold s; ring
  have member (a' : ℝ) (ha : a' ∈ Tube.Labels r) : a' ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact ha
  have der (a' : ℝ) (ha : a' ∈ Tube.Labels r) : HasDerivAt X (J a') a' :=
    d.normalPosition_deriv y hs (member _ ha)
  have tube := (slices d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  have tube' : Tube.Slice J r (tubeLow i k) (tubeHigh i w) η (y.val 0) := by
    unfold η
    rw [← dt]
    exact tube
  constructor
  · intro a' ha
    rw [add_comm η,mul_add,mul_add]
    exact ⟨(tube'.moving hm ha).1,(tube'.moving hm ha).2,tube'.displacement hm der ha⟩
  intro x hx scale
  have small := radius r d.T (d.right.trans_eq right) (h.trial_last z).duration s hs
  have time : 0 < η := mul_pos he.1 (sub_pos.mpr ht.2)
  have width : tubeHigh i w / tubeLow i k * η ≤ (r/4)^2 := by
    unfold η
    rw [← dt]
    exact small
  obtain ⟨a',ha,eq,_⟩ := tube'.root time hm width der hx
  have member' : a' ∈ Tube.Labels r := Ioo_subset_Icc_self ha
  have step := h.physical_read started z ht (member _ member')
  have axis : h.physicalPoint z t a' = event t x z := by
    change event t (X a') z = _
    rw [eq]
  have bound := measure d left right src row (col d src row init) y s hs tube m hm a' member'
  have read : D db u.sol (event t x z) = D db u.sol (physicalRay d.q d.F (normalLabel y a') s) :=
    DFunLike.congr_fun (axis ▸ step.2.2.2.2) db
  have cost : ε*(d.T-s)+|normalPosition d.q d.F y s a' -
      normalPosition d.q d.F y s m|^((2:ℝ)/3) = scale := by
    change ε*(d.T-s)+|X a'-X m|^((2:ℝ)/3) = _
    rw [dt,eq]
  dsimp only at bound
  rw [cost] at bound
  have pos : 0 < scale := add_pos_of_pos_of_nonneg time (Real.rpow_nonneg (abs_nonneg _) _)
  rw [read]
  refine ⟨axis ▸ step.2.2.1,(div_le_iff₀ pos).mpr ?_,(le_div_iff₀ pos).mpr ?_⟩
  · rw [mul_comm _ scale]
    exact bound.2.1
  · rw [mul_comm _ scale]
    exact bound.2.2

#print axioms Budget.entry_column
#print axioms Budget.cartesian
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
