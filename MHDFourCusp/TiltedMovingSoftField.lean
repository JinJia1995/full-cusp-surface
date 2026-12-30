import MHDFourCusp.TiltedMovingPacked
import MHDFourCusp.TiltedMovingSoftMaximal

/-!
# Unwinding the actual high jets in physical time
-/
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000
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

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

private theorem physical_inner (started : 0 < t₀)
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

theorem Budget.high_field (w : Budget) (i : Family) (m : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ H ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      (∀ z, ε^50/16 ≤ T z) →
      (∀ z, let s := h.trial z
        Cut.HighField a b s.q s.F ε s.T (m+3) H) →
      ∀ v ∈ Roof.below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field v ∧
        ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j h.field v‖ ≤ C := by
  obtain ⟨L,_,inv⟩ := unwind_cell_bounds_order (w.A 0) (w.C 0) m
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.time_c1 i] with ε he reg
  intro H cost
  refine ⟨(Nat.factorial m:ℝ)*(4^m*H)*(max 1 L)^m,by positivity,?_⟩
  intro ξ u q₀ a b t₀ κ r T Y h started hr left right lo up late price v hv
  let z := v.2.1
  let d := h.trial z
  let f := state (Lifted.representative u d.q)
  have same := h.field_germ lo up (reg h lo up).1.continuous hv
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) z
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq ((h.stop z).symm.trans (h.time z))⟩
  let x := (v.1,Lifted.side y.val,y.val 0)
  have regular : ContDiffAt ℝ ∞ (Lifted.lift t₀ f) x := h.physical_inner started z phase hs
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
  refine compose_order_normed m hU line (by positivity : 0 ≤ 4^m*H) (le_max_left 1 L) ?_
    (fun j hj => (hL j hj).trans (le_max_right _ _)) n hn
  intro j hj
  rw [unwind_eq]
  have eq := (close.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) close.self_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at eq
  have lower : ε^50/16 ≤ d.T := (late z).trans_eq ((h.stop z).symm.trans (h.time z))
  exact (congrArg norm eq).trans_le
    ((iterated_norm_of_cartesian_words cost act j
      (fun β hβ => price z lower _ hs y β (Nat.add_le_add_right (hβ.trans_le hj) 3))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj) cost))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.high_field
