import MHDFourCusp.TiltedMovingSlant
import MHDFourCusp.TiltedMovingPath

/-!
# Actual angular-normal mixed derivatives, before and after contact

Both components are taken from the physical pressure potential of
one development. Symmetry is used only at regular points. The two
equalities survive the limit to the variable terminal time.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X ea et)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab angle_in follow)
open Lifted (readTilt)
open scoped ContDiff

namespace Roof

def rowAt (u : Angles) : Angles →L[ℝ] ℝ :=
  u 0 • ContinuousLinearMap.proj 0 + u 1 • ContinuousLinearMap.proj 1

theorem rowAt_eval (u v : Angles) : rowAt u v = v 0 * u 0 + v 1 * u 1 := by
  change u 0 * v 0 + u 1 * v 1 = _
  ring

theorem rowAt_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Angles} {x : E} {n : WithTop ℕ∞} (sm : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun z => rowAt (f z)) x := by
  have ap (i : Fin 2) : ContDiffAt ℝ n (fun z => f z i) x :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp (f := f) x sm
  exact ((ap 0).smul contDiffAt_const).add ((ap 1).smul contDiffAt_const)

theorem vertical_angular {v : X} {Φ J : X → ℝ} {K : X → Angles}
    (sm : ContDiffAt ℝ ∞ Φ v) (sk : ContDiffAt ℝ ∞ K v) (u : Angles)
    (normal : J =ᶠ[𝓝 v] fun x => fderiv ℝ Φ x ea)
    (trans : rowAt u ∘ K =ᶠ[𝓝 v] fun x => fderiv ℝ Φ x (angle_in u)) :
    fderiv ℝ J v (angle_in u) = rowAt u (fderiv ℝ K v ea) := by
  have d := (sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have along := (rowAt u).hasFDerivAt.comp v (sk.differentiableAt (by simp)).hasFDerivAt
  have read : rowAt u (fderiv ℝ K v ea) = fderiv ℝ (rowAt u ∘ K) v ea := by
    rw [along.fderiv]
    rfl
  rw [read,normal.fderiv_eq,trans.fderiv_eq,
    fderiv_clm_apply d (differentiableAt_const ea),
    fderiv_clm_apply d (differentiableAt_const (angle_in u))]
  simpa using (sm.isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by simp]
    exact WithTop.coe_le_coe.mpr le_top) (angle_in u) ea)

theorem vertical_angular_twice {v : X} {J : X → ℝ} {K : X → Angles}
    (sm : ContDiffAt ℝ ∞ J v) (sk : ContDiffAt ℝ ∞ K v) (u : Angles)
    (eq : (fun x => fderiv ℝ J x (angle_in u)) =ᶠ[𝓝 v] fun x =>
      rowAt u (fderiv ℝ K x ea)) :
    fderiv ℝ (fderiv ℝ J) v (angle_in u) ea =
      rowAt u (fderiv ℝ (fderiv ℝ K) v ea ea) := by
  have d := (sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dk := (sk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have lhs := (ContinuousLinearMap.apply ℝ ℝ (angle_in u)).hasFDerivAt.comp v d.hasFDerivAt
  have rhs := (rowAt u).hasFDerivAt.comp v
    ((ContinuousLinearMap.apply ℝ Angles ea).hasFDerivAt.comp v dk.hasFDerivAt)
  have same := DFunLike.congr_fun (lhs.unique (rhs.congr_of_eventuallyEq eq)) ea
  have symm := sm.isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by simp]
    exact WithTop.coe_le_coe.mpr le_top) (angle_in u) ea
  exact symm.trans same

end Roof

variable {ε t₀ κ c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem position_smooth (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    {v : X} (hv : v ∈ below T (a 0) (b 0)) :
    ContDiffAt ℝ ∞ h.position v := by
  let z := v.2.1
  let d := h.trial z
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) z
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq ((h.stop z).symm.trans (h.time z))⟩
  have sm : ContDiffAt ℝ ∞ d.q.Φ (Lifted.point t₀ (v.1,Lifted.side y.val,y.val 0)) := by
    have hd := (d.data v.1 hs y).1.graph
    rw [d.clock,center_speed phase y (fun _ => rfl),mul_one] at hd
    rw [Lifted.direct]
    exact hd
  have regular : ContDiffAt ℝ ∞ (Lifted.lift t₀ d.q.Φ) (v.1,Lifted.side y.val,y.val 0) :=
    sm.comp (f := Lifted.point t₀) _ (Lifted.point_smooth t₀).contDiffAt
  have atV := (Lifted.move_back (v := v) (h.periodic z) lab phase regular).1
  exact atV.congr_of_eventuallyEq ((h.joint_germ lo up g hv).mono fun _ eq => congrArg Prod.fst eq)

theorem physical_curl (started : 0 < t₀) (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    (smooth : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing x)
    (sl : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.slant x)
    {v : X} (hv : v ∈ below T (a 0) (b 0)) (e : Angles) :
    fderiv ℝ h.spacing v (angle_in e) = Roof.rowAt e (fderiv ℝ h.slant v ea) ∧
    fderiv ℝ (fderiv ℝ h.spacing) v (angle_in e) ea =
      Roof.rowAt e (fderiv ℝ (fderiv ℝ h.slant) v ea ea) := by
  have op : IsOpen (below T (a 0) (b 0)) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((Roof.open_slab _ _).preimage continuous_snd))
  have eq (x) (hx : x ∈ below T (a 0) (b 0)) :
      fderiv ℝ h.spacing x (angle_in e) = Roof.rowAt e (fderiv ℝ h.slant x ea) := by
    refine Roof.vertical_angular (h.position_smooth lo up g hx) (sl x hx) e ?_ ?_
    · filter_upwards [op.mem_nhds hx] with y hy
      rw [(h.position_deriv started lo up g hy).fderiv]
      change (h.field y).2.1.1 = _ * (0:ℝ) + (h.field y).2.1.1 * 1 +
        (h.field y).2.1.2 0 * 0 + (h.field y).2.1.2 1 * 0
      simp
    · filter_upwards [op.mem_nhds hx] with y hy
      rw [Function.comp_apply,Roof.rowAt_eval,(h.position_deriv started lo up g hy).fderiv]
      change (h.field y).2.1.2 0 * e 0 + (h.field y).2.1.2 1 * e 1 =
        _ * (0:ℝ) + (h.field y).2.1.1 * 0 +
        (h.field y).2.1.2 0 * e 0 + (h.field y).2.1.2 1 * e 1
      simp
  exact ⟨eq _ hv,Roof.vertical_angular_twice (smooth _ hv) (sl _ hv) e
    (eventually_of_mem (op.mem_nhds hv) eq)⟩

end CenteredPencil

namespace Roof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {a b τ C : ℝ} {q : Angles → ℝ} {z : Angles}

/-- Limits of the same first and second physical derivatives. -/
theorem follow_limits (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (inside : ∀ y, q y ∈ Ioo a b) (sm : ∀ x ∈ below T a b, ContDiffAt ℝ ∞ f x)
    (pay : ∀ x ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (z : Angles) :
    Tendsto (fun r => fderiv ℝ f (inset T r (sectionAt q z))) (𝓝[<] 0)
      (𝓝 (follow T q (fderiv ℝ f) z)) ∧
    Tendsto (fun r => fderiv ℝ (fderiv ℝ f) (inset T r (sectionAt q z))) (𝓝[<] 0)
      (𝓝 (follow T q (fderiv ℝ (fderiv ℝ f)) z)) := by
  have mem : sectionAt q z ∈ slab a b := inside z
  have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (sm v hv).fderiv_right (by simp)
  have sm₂ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) v :=
    (sm₁ v hv).fderiv_right (by simp)
  have second (v) (hv : v ∈ below T a b) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ C := by
    have s := pay v hv (0+1+1) (by decide)
    simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at s
    exact s
  have third (v) (hv : v ∈ below T a b) := pay v hv (0+1+1+1) le_rfl
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at third
  exact ⟨(uniform hτ lo sm₁ second).1.tendsto_at mem,(uniform hτ lo sm₂ third).1.tendsto_at mem⟩

end Roof

theorem CenteredPencil.contact_curl {C D : ℝ}
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    (smooth : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing x)
    (sl : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.slant x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.spacing x‖ ≤ C)
    (price : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.slant x‖ ≤ D) (z e : Angles) :
    follow T h.label (fderiv ℝ h.spacing) z (angle_in e) =
      Roof.rowAt e (follow T h.label (fderiv ℝ h.slant) z ea) ∧
    follow T h.label (fderiv ℝ (fderiv ℝ h.spacing)) z (angle_in e) ea =
      Roof.rowAt e (follow T h.label (fderiv ℝ (fderiv ℝ h.slant)) z ea ea) := by
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  obtain ⟨j₁,j₂⟩ := Roof.follow_limits hτ h.floor h.label_inside smooth pay z
  obtain ⟨k₁,k₂⟩ := Roof.follow_limits hτ h.floor h.label_inside sl price z
  have inside : Roof.sectionAt h.label z ∈ slab (a 0) (b 0) := h.label_inside z
  have live := Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)
  have row := (Roof.rowAt e).continuous
  constructor
  · refine tendsto_nhds_unique (j₁.eval_const (angle_in e))
      ((row.continuousAt.tendsto.comp (k₁.eval_const ea)).congr' ?_)
    filter_upwards [live] with r hr
    exact (h.physical_curl started lo up g smooth sl (Roof.inset_mem h.floor hr inside) e).1.symm
  · refine tendsto_nhds_unique ((j₂.eval_const (angle_in e)).eval_const ea)
      ((row.continuousAt.tendsto.comp ((k₂.eval_const ea).eval_const ea)).congr' ?_)
    filter_upwards [live] with r hr
    exact (h.physical_curl started lo up g smooth sl (Roof.inset_mem h.floor hr inside) e).2.symm

#print axioms CenteredPencil.physical_curl
#print axioms CenteredPencil.contact_curl
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
