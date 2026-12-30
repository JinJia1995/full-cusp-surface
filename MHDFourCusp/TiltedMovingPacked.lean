import MHDFourCusp.TiltedMovingLifted

/-!
# Uniform physical derivatives for the entire measured packed state

Change variables after identifying the periodic representative with
the original packed field as a germ on the active cell. The actual
trial map is only tested at the time in the open history. Equality
on the closed spatial cell retains both seam derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open FullSine (X)
open PressureRows (Chart Axis dy D db)
open CartesianEnergy (perturbedProblem)
open History (speed)
open scoped ContDiff

variable {ε t₀ κ r : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {w : Budget}
    {z : Angles} {p : Slope} {T : Angles → ℝ} {Y : Angles → Point}

namespace Lifted

theorem unwind_read {E : Type*}
    (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) w)
    (f : Point → E) (hk : 0 < κ) (hκ : κ ≤ 1/12) (hp : ‖p‖ ≤ κ)
    (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (v : X) (angle : v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi)) (label : v.2.2 ∈ Icc (-r) r) :
    lift t₀ f v = ((f ∘ d.F) ∘ unwind κ p z) v := by
  let Y : Strip.Point 2 := Fin.cases v.2.2 v.2.1
  have hy : Y ∈ Icc a b := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,left] using label.1
      | succ j => simpa [Y,lo] using angle.1 j
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,right] using label.2
      | succ j => simpa [Y,up] using angle.2 j
  let y : Icc a b := ⟨Y,hy⟩
  have diff : offset z y = v.2.1-z := by
    funext j
    simp [offset,y,Y]
  have g : 0 < speed κ p (v.2.1-z) := (by norm_num : (0:ℝ) < 1/2).trans_le
    (FullCover.torus_rate hk hκ hp _).1
  change f (atLabel (t₀+v.1) y) = f (d.F (atLabel (v.1 / speed κ p (v.2.1-z)) y))
  rw [d.clock,diff,div_mul_cancel₀ _ g.ne']

theorem move_back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • dy j))
    {v : X} {y : Icc a b} (lab : y.val 0 = v.2.2)
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v.2.1 y j)
    (sm : ContDiffAt ℝ ∞ (lift t₀ f) (v.1,side y.val,y.val 0)) :
    ContDiffAt ℝ ∞ (lift t₀ f) v ∧ ∀ j : ℕ,
      iteratedFDeriv ℝ j (lift t₀ f) v = iteratedFDeriv ℝ j (lift t₀ f) (v.1,side y.val,y.val 0) := by
  let δ : X := (0,offset v.2.1 y,0)
  have base : v+δ = (v.1,side y.val,y.val 0) := by
    ext j <;> simp [δ,lab,offset,side]
  have e : (fun w => lift t₀ f (w+δ)) = lift t₀ f := funext (lift_period per phase)
  constructor
  · have g : ContDiffAt ℝ ∞ (lift t₀ f) (v+δ) := by rw [base]; exact sm
    have gl : ContDiffAt ℝ ∞ (fun w => lift t₀ f (w+δ)) v :=
      g.comp (f := fun w : X => w+δ) v (contDiffAt_id.add contDiffAt_const)
    rwa [e] at gl
  · intro j
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := lift t₀ f) j δ v
    rwa [e,base] at h

end Lifted

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem field_germ (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    {v : X} (hv : v ∈ Roof.below T (a 0) (b 0)) :
    h.field =ᶠ[𝓝 v] Lifted.lift t₀ (state (Lifted.representative u (h.trial v.2.1).q)) :=
  (h.joint_germ lo up g hv).mono fun _ eq => congrArg Prod.snd eq

theorem field_pullback (started : 0 < t₀)
    (z : Angles) {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    {s : ℝ} (hs : s ∈ Ico 0 (h.trial z).T) :
    let d := h.trial z
    (state (Lifted.representative u d.q) ∘ d.F) =ᶠ[𝓝 (atLabel s y)] (state d.q ∘ d.F) := by
  intro d
  have e := h.active_germ started z phase hs
  have close : state (Lifted.representative u d.q) =ᶠ[𝓝 (d.F (atLabel s y))] state d.q := by
    rw [d.clock,center_speed phase y (fun _ => rfl),mul_one]
    exact e
  exact close.comp_tendsto (d.data s hs y).2.1.diff.continuousAt.tendsto

private theorem field_inner (started : 0 < t₀)
    (z : Angles) {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    {s : ℝ} (hs : s ∈ Ico 0 (h.trial z).T) :
    ContDiffAt ℝ ∞ (Lifted.lift t₀ (state (Lifted.representative u (h.trial z).q)))
      (s,Lifted.side y.val,y.val 0) := by
  have actual := h.active_germ started z phase hs
  have sm := ((h.trial z).data s hs y).1.packed
  rw [(h.trial z).clock,center_speed phase y (fun _ => rfl),mul_one] at sm
  have c : ContDiffAt ℝ ∞ (state (Lifted.representative u (h.trial z).q))
      (Lifted.point t₀ (s,Lifted.side y.val,y.val 0)) := by
    rw [Lifted.direct]
    exact sm.congr_of_eventuallyEq actual
  exact c.comp _ (Lifted.point_smooth t₀).contDiffAt

end CenteredPencil

/-- Identical jet constants for all centers and the same physical
development, without an assumption on the derivatives of the slope
selection. -/
theorem Budget.field_bounds (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      ∀ v ∈ Roof.below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field v ∧
        ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j h.field v‖ ≤ C := by
  obtain ⟨L,_,inv⟩ := unwind_cell_bounds_order (w.A 0) (w.C 0) 12
  have hb := w.hB
  refine ⟨(Nat.factorial 12:ℝ)*(4^12*(w.B₀+2))*(max 1 L)^12,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.time_c1 i,w.packed_bound i] with ε he reg price
  intro ξ u q₀ a b t₀ κ r T Y h started hr left right lo up v hv
  let z := v.2.1
  let d := h.trial z
  let f := state (Lifted.representative u d.q)
  have same := h.field_germ lo up (reg h lo up).1.continuous hv
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) z
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq ((h.stop z).symm.trans (h.time z))⟩
  let x := (v.1,Lifted.side y.val,y.val 0)
  have regular : ContDiffAt ℝ ∞ (Lifted.lift t₀ f) x := h.field_inner started z phase hs
  obtain ⟨sm,jet_move⟩ := Lifted.move_back
    (Lifted.state_periodic u (h.periodic z)) lab phase regular
  refine ⟨sm.congr_of_eventuallyEq same,?_⟩
  intro n hn
  have e := (same.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) same.self_of_nhds n
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at e
  apply (congrArg norm (e.trans (jet_move n))).trans_le
  have normal : x.2.2 ∈ Icc (-r) r := by
    rw [← left,← right]
    exact ⟨y.property.1 0,y.property.2 0⟩
  have angle : x.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) := by
    constructor <;> intro j
    · change 0 ≤ y.val j.succ
      rw [← lo j]
      exact y.property.1 _
    · change y.val j.succ ≤ 2*Real.pi
      rw [← up j]
      exact y.property.2 _
  let U := unwind κ (h.p z) z
  have unit : speed κ (h.p z) (Lifted.side y.val-z) = 1 :=
    center_speed phase y (fun _ => rfl)
  have unwind_eq : U x = atLabel v.1 y := by
    have labels : (Fin.cases (y.val 0) (Lifted.side y.val) : Strip.Point 2) = y.val := by
      funext j
      cases j using Fin.cases <;> rfl
    change atLabel (v.1 / speed κ (h.p z) (Lifted.side y.val-z))
      (Fin.cases (y.val 0) (Lifted.side y.val)) = _
    rw [unit,div_one,labels]
  have hU : ContDiff ℝ ∞ U := unwind_smooth h.small (h.supports.size z) z
  have close : f ∘ d.F =ᶠ[𝓝 (atLabel v.1 y)] state d.q ∘ d.F :=
    h.field_pullback started z phase hs
  have act := (d.data _ hs y).2.2.2.1.self_of_nhds
  have line : ContDiffAt ℝ ∞ (f ∘ d.F) (U x) := by
    rw [unwind_eq]
    exact act.congr_of_eventuallyEq close
  have changeVar := on_closed_cell_normed hr angle normal regular (line.comp x hU.contDiffAt)
    (Lifted.unwind_read d f h.positive h.small (h.supports.size z) left right lo up) n
  apply (congrArg norm changeVar).trans_le
  have small : |x.1| ≤ 4 := by
    change |v.1| ≤ 4
    rw [abs_of_pos hv.1]
    linarith only [hv.2.1,(h.duration z).2,pow_le_one₀ he.1.le he.2.le (n := 50)]
  have hy := d.sub y.property
  have hL := (inv z x h.small (h.supports.size z) small angle ⟨hy.1 0,hy.2 0⟩).2
  refine compose_order_normed 12 hU line (by positivity : 0 ≤ 4^12*(w.B₀+2)) (le_max_left 1 L) ?_
    (fun j hj => (hL j hj).trans (le_max_right _ _)) n hn
  intro j hj
  rw [unwind_eq]
  have eq := (close.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) close.self_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at eq
  have cost : 0 ≤ w.B₀+2 := by positivity
  exact (congrArg norm eq).trans_le
    ((iterated_norm_of_cartesian_words cost act j
      (fun β hβ => price d _ hs y β (hβ.trans_le hj))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj) cost))

#print axioms Budget.field_bounds
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
