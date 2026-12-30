import MHDFourCusp.TiltedMovingRoof
import ImplicitBranch
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Recover the contact label and gain one derivative of the time graph

At a spacing zero the whole terminal spacing has an interior minimum.
All horizontal derivatives therefore vanish at fixed contact label.
This determines the derivative of the time separately from the
implicit equation for the critical label.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open scoped ContDiff

variable {a b τ B : ℝ} {T q : Angles → ℝ} {H G : Base → ℝ} {n : ℕ}
    {L : Base → X →L[ℝ] ℝ} {f : X → ℝ}

/-- Implicit inversion of a strictly increasing scalar function on each
open fiber. No continuity of the given root selection is assumed. -/
theorem implicit_center (hn : 1 ≤ n) (sm : ContDiffOn ℝ n H (slab a b))
    (bend : ∀ x ∈ slab a b, 0 < fderiv ℝ H x (0,1))
    (inside : ∀ z, q z ∈ Ioo a b) (zero : ∀ z, H (z,q z) = 0) :
    ContDiff ℝ n q := by
  have one : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have reg (x) (hx : x ∈ slab a b) := (sm x hx).contDiffAt ((open_slab a b).mem_nhds hx)
  have unique (z : Angles) : StrictMonoOn (fun t : ℝ => H (z,t)) (Ioo a b) := by
    have step (t) (ht : t ∈ Ioo a b) :
        HasDerivAt (fun r : ℝ => H (z,r)) (fderiv ℝ H (z,t) (0,1)) t :=
      ((reg (z,t) ht).differentiableAt one).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (step t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(step t (interior_subset ht)).deriv]
    exact bend (z,t) (show t ∈ Ioo a b from interior_subset ht)
  rw [contDiff_iff_contDiffAt]
  intro z
  let x : Base := (z,q z)
  let W : Base → Base := fun p => (p.1,H p)
  let A := (ContinuousLinearMap.fst ℝ Angles ℝ).prod (fderiv ℝ H x)
  have hx : x ∈ slab a b := inside z
  have d : HasFDerivAt W A x :=
    (ContinuousLinearMap.fst ℝ Angles ℝ).hasFDerivAt.prodMk
      ((reg x hx).differentiableAt one).hasFDerivAt
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,t⟩ e
    change (v,fderiv ℝ H x (v,t)) = (0,0) at e
    have hv : v = 0 := congrArg Prod.fst e
    subst v
    have ht : fderiv ℝ H x (0,t) = 0 := congrArg Prod.snd e
    rw [show ((0,t) : Base) = t • ((0,1) : Base) by simp,map_smul,smul_eq_mul] at ht
    rw [(mul_eq_zero.mp ht).resolve_right (bend _ hx).ne']
    rfl
  obtain ⟨J,hJ⟩ := Branch.derivative_equiv _ inj
  have de : HasFDerivAt W (J : Base →L[ℝ] Base) x := hJ.symm ▸ d
  have sW : ContDiffAt ℝ n W x := contDiffAt_fst.prodMk (reg x hx)
  let I := sW.toPartialHomeomorph W de one
  have src : x ∈ I.source := sW.mem_toPartialHomeomorph_source de one
  have wx : W x = (z,0) := Prod.ext rfl (zero z)
  have sy : ContDiffAt ℝ n I.symm (z,0) :=
    wx ▸ (show ContDiffAt ℝ n I.symm (W x) from sW.to_localInverse de one)
  let e := fun y : Angles => ((y,0) : Base)
  have es : ContDiff ℝ n e := contDiff_id.prodMk contDiff_const
  have sy' : ContDiffAt ℝ n I.symm (e z) := sy
  have sg : ContDiffAt ℝ n (I.symm ∘ e) z := sy'.comp z es.contDiffAt
  have pre : (I.symm ∘ e) z = x := by
    change I.symm (z,0) = x
    rw [← wx]
    exact I.left_inv src
  have tgt : e z ∈ I.target := by
    change (z,0) ∈ I.target
    rw [← wx]
    exact I.map_source src
  have mem : (I.symm ∘ e) z ∈ slab a b := by rw [pre]; exact hx
  refine sg.snd.congr_of_eventuallyEq ?_
  filter_upwards [es.continuous.continuousAt (I.open_target.mem_nhds tgt),
    sg.continuousAt ((open_slab a b).mem_nhds mem)] with y hy hmem
  let v : Base := I.symm (e y)
  have eq : W v = (y,0) := I.right_inv hy
  have hv : v.1 = y := congrArg Prod.fst eq
  have h₀ : H v = 0 := congrArg Prod.snd eq
  have h₁ : H (y,v.2) = 0 := by rw [← hv]; exact h₀
  exact (unique y).injOn (inside y) hmem ((zero y).trans h₁.symm)

def angle_in : Angles →L[ℝ] X :=
  (0 : Angles →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Angles).prod 0)

def angle_derivative (A : X →L[ℝ] ℝ) : Angles →L[ℝ] ℝ :=
  (-(A et))⁻¹ • (A.comp angle_in)

def normal (L : Base → X →L[ℝ] ℝ) (x : Base) := L x ea

theorem graph_apply (g : Differentiable ℝ T) (x v : Base) :
    fderiv ℝ (graph T) x v = (fderiv ℝ T x.1 v.1,v) := by
  have d : HasFDerivAt (graph T)
      (((fderiv ℝ T x.1).comp (ContinuousLinearMap.fst ℝ Angles ℝ)).prod
        (ContinuousLinearMap.id ℝ Base)) x :=
    ((g x.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ Angles ℝ).hasFDerivAt).prodMk
      (hasFDerivAt_id _)
  rw [d.fderiv]
  rfl

theorem critical_point (g : Differentiable ℝ T)
    (diff : ∀ x ∈ slab a b, HasFDerivAt G ((L x).comp (fderiv ℝ (graph T) x)) x)
    (good : ∀ x ∈ slab a b, 0 ≤ G x)
    {x : Base} (hx : x ∈ slab a b) (zero : G x = 0) (fall : L x et < 0) :
    normal L x = 0 ∧ fderiv ℝ T x.1 = angle_derivative (L x) := by
  have hmin : IsLocalMin G x :=
    eventually_of_mem ((open_slab a b).mem_nhds hx) fun y hy => zero.trans_le (good y hy)
  have vanish (v : Base) : L x (fderiv ℝ T x.1 v.1,v) = 0 := by
    rw [← graph_apply g x v]
    exact DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero (diff x hx)) v
  constructor
  · have h := vanish (0,1)
    simp only [map_zero] at h
    exact h
  · apply ContinuousLinearMap.ext
    intro v
    have h := vanish (v,0)
    change L x (fderiv ℝ T x.1 v,v,0) = 0 at h
    have split : ((fderiv ℝ T x.1 v,v,0) : X) =
        (fderiv ℝ T x.1 v) • et + angle_in v := by
      change ((_,v,0) : X) = _ • et + ((0,v,0) : X)
      simp [et]
    rw [split,map_add,map_smul,smul_eq_mul] at h
    change fderiv ℝ T x.1 v = (-(L x et))⁻¹ * L x (angle_in v)
    rw [eq_inv_mul_iff_mul_eq₀ (neg_pos.mpr fall).ne']
    linarith only [h]

theorem improve (hn : 1 ≤ n) (g : ContDiff ℝ n T)
    (trace : ContDiffOn ℝ n L (slab a b))
    (bend : ∀ x ∈ slab a b, 0 < fderiv ℝ (normal L) x (0,1))
    (inside : ∀ z, q z ∈ Ioo a b)
    (stationary : ∀ z, normal L (z,q z) = 0)
    (fall : ∀ z, L (z,q z) et < 0)
    (derivative : ∀ z, fderiv ℝ T z = angle_derivative (L (z,q z))) :
    ContDiff ℝ n q ∧ ContDiff ℝ (n+1 : ℕ) T := by
  have sm : ContDiffOn ℝ n (normal L) (slab a b) := trace.clm_apply contDiffOn_const
  have label := implicit_center hn sm bend inside stationary
  have limit : ContDiff ℝ n (fun z => L (z,q z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have mem : (z,q z) ∈ slab a b := inside z
    exact ((trace _ mem).contDiffAt ((open_slab a b).mem_nhds mem)).comp z
      (contDiffAt_id.prodMk label.contDiffAt)
  refine ⟨label,?_⟩
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine ⟨g.differentiable (by exact_mod_cast hn),by simp,?_⟩
  rw [show fderiv ℝ T = fun z => angle_derivative (L (z,q z)) from funext derivative]
  have decay : ContDiff ℝ n (fun z => (-(L (z,q z) et))⁻¹) :=
    (limit.clm_apply contDiff_const).neg.inv fun z => (neg_pos.mpr (fall z)).ne'
  exact decay.smul (limit.clm_comp contDiff_const)

/-- The implicit label equation uses a derivative of the spacing.
An input bound through order n + 2 yields a Cⁿ label and a Cⁿ⁺¹ time,
including the angular seams. -/
theorem advance (hn : 1 ≤ n) (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (g : ContDiff ℝ 1 T)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+2 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (good : ∀ x ∈ slab a b, 0 ≤ terminal T f x)
    (inside : ∀ z, q z ∈ Ioo a b)
    (zero : ∀ z, terminal T f (z,q z) = 0)
    (bend : ∀ x ∈ slab a b, 0 < fderiv ℝ (normal (terminal T (fderiv ℝ f))) x (0,1))
    (fall : ∀ z, terminal T (fderiv ℝ f) (z,q z) et < 0) :
    ContDiff ℝ n q ∧ ContDiff ℝ (n+1 : ℕ) T := by
  have sm (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (smooth v hv).fderiv_right (by simp)
  have shift (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n+1) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact bound v hv _ (Nat.succ_le_succ hj)
  have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using shift v hv 0 (Nat.zero_le _)
  have second (v) (hv : v ∈ below T a b) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B := by
    have h := shift v hv (0 + 1) (Nat.succ_le_succ (Nat.zero_le _))
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at h
  have eq (z) := critical_point (L := terminal T (fderiv ℝ f)) (g.differentiable le_rfl)
    (fun _ hx => terminal_deriv hτ lo g smooth first second hx)
    good (show (z,q z) ∈ slab a b from inside z) (zero z) (fall z)
  have step (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (reg : ContDiff ℝ m T) :
      ContDiff ℝ m q ∧ ContDiff ℝ (m+1 : ℕ) T :=
    improve hm reg (terminal_smooth m hτ lo reg sm
      (fun v hv j hj => shift v hv j (hj.trans (Nat.succ_le_succ hmn)))) bend inside
        (fun z => (eq z).1) fall (fun z => (eq z).2)
  have all (m : ℕ) (hm : m ≤ n) : ContDiff ℝ (m+1 : ℕ) T := by
    induction m with
    | zero => simpa using g
    | succ m ih => exact (step _ (Nat.succ_pos _) hm (ih (Nat.le_of_succ_le hm))).2
  exact step n hn le_rfl ((all n le_rfl).of_le (by simp))

#print axioms implicit_center
#print axioms critical_point
#print axioms advance
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
