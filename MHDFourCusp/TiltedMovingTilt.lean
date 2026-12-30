import MHDFourCusp.TiltedMovingPosition
import MHDFourCusp.TiltedMovingDrift

/-!
# The angular tilt and all its physical derivatives from a plane comparison

The entrance estimate is used in ordinary Cartesian words on Φ.
Actual physical derivatives are translated only through a permitted
period. In the open moving slab, the ordinary vertical interval has
length at most 2 ε^50, with no clock factors or transverse derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 6900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart Axis dy D)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab)
open scoped ContDiff

variable {ε t₀ κ c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

namespace Lifted

def tilt (q : Chart) (x : Point) : Angles := fun j => q.K j x

def readTilt : Q →L[ℝ] Angles :=
  (ContinuousLinearMap.snd ℝ ℝ Angles).comp (Frame.G (Fin 2) State)

theorem tilt_smooth {q : Chart} {x : Point} (h : ContDiffAt ℝ ∞ q.Φ x) :
    ContDiffAt ℝ ∞ (tilt q) x := by
  apply contDiffAt_pi.mpr
  intro j
  exact step_smooth h (some j.succ)

theorem tilt_period {q : Chart} {v : Point} (h : Function.Periodic q.Φ v) :
    Function.Periodic (tilt q) v := by
  intro x
  funext j
  unfold tilt Chart.K D
  rw [← fderiv_comp_add_right v,funext h]

theorem tilt_germ {P : Problem 2 State} {u : Development P} {g : Icc a b → ℝ}
    (d : Trial u q₀ t₀ i ε g w) (y : Icc a b) (src : Source u q₀ t₀ ε c k A a b) :
    tilt d.q =ᶠ[𝓝 (atLabel t₀ y)] tilt q₀ := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  simp only [d.clock,zero_mul,add_zero] at hd
  have meet : d.q.graph (atLabel t₀ y) = q₀.graph (atLabel t₀ y) := by
    simp only [Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] q₀.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact (src.field y).symm)
  have germ := chart_germ_at_meeting (by rw [d.row]) hd.1 (src.smooth y) (d.initial y) agree
  exact (germ.fderiv (𝕜 := ℝ)).mono fun _ h => funext (fun j => DFunLike.congr_fun h (dy j))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem plane_tilt (π : Point →L[ℝ] F) (hπ : ∀ j : Axis, π (dy j) = 0)
    (f : F → ℝ) (j : Axis) : step (some j.succ) (f ∘ π) = fun _ => 0 := by
  funext x
  change fderiv ℝ (f ∘ π) x (dy j) = 0
  by_cases hd : DifferentiableAt ℝ (f ∘ π) x
  · let line := fun r : ℝ => x + r • dy j
    have path : HasDerivAt line (dy j) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (dy j)).const_add x
    have at₀ : line 0 = x := by simp [line]
    have reg : DifferentiableAt ℝ (f ∘ π) (line 0) := at₀.symm ▸ hd
    have along := reg.hasFDerivAt.comp_hasDerivAt 0 path
    have same : (f ∘ π) ∘ line = fun _ => f (π x) := by
      funext r
      simp [line,hπ]
    rw [same,at₀] at along
    exact along.unique (hasDerivAt_const 0 _)
  · rw [fderiv_zero_of_not_differentiableAt hd,ContinuousLinearMap.zero_apply]

theorem small_tilt_word {x p : Point} (sm : ContDiffAt ℝ ∞ q₀.Φ x)
    (π : Point →L[ℝ] F) (hπ : ∀ j : Axis, π (dy j) = 0) (f : F → ℝ)
    (compare : ∀ α : Word, α.length ≤ 12 →
       ‖jet α q₀.Φ x - jet α (f ∘ π) p‖ ≤ ε^110) (β : Word) (hβ : β.length ≤ 11) :
    ‖jet β (tilt q₀) x‖ ≤ ε^110 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε^110)).mpr
  intro j
  let pr := (ContinuousLinearMap.proj j : Angles →L[ℝ] ℝ)
  have bound := compare (some j.succ :: β) (by rw [List.length_cons]; omega)
  simp only [jet_cons,plane_tilt π hπ f j,jet_zero,sub_zero] at bound
  change ‖jet β (fun z => pr (tilt q₀ z)) x‖ ≤ ε^110 at bound
  rw [jet_linear (tilt_smooth sm) pr β] at bound
  exact bound

theorem point_bound (t₀ : ℝ) (v : X) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (point t₀) v‖ ≤ (1+‖axes‖)^j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (point t₀) = fun _ => axes
      from funext (fun x => (point_deriv t₀ x).fderiv)]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero,pow_one]
      exact le_add_of_nonneg_left zero_le_one
    | succ j =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity

def tiltPrice : ℝ := ((11:ℕ).factorial : ℝ)*4^11*(1+‖axes‖)^11

theorem tiltPrice_nonneg : 0 ≤ tiltPrice := by unfold tiltPrice; positivity

theorem tilt_entry_bound (t₀ : ℝ) (v : X) (sm : ContDiffAt ℝ ∞ q₀.Φ (point t₀ v))
    (π : Point →L[ℝ] F) (hπ : ∀ j : Axis, π (dy j) = 0) (f : F → ℝ) {p : Point}
    (compare : ∀ α : Word, α.length ≤ 12 →
       ‖jet α q₀.Φ (point t₀ v) - jet α (f ∘ π) p‖ ≤ ε^110) (n : ℕ) (hn : n ≤ 11) :
    ‖iteratedFDeriv ℝ n (lift t₀ (tilt q₀)) v‖ ≤ tiltPrice*ε^110 := by
  let U := _root_.interior {x | ContDiffAt ℝ n (tilt q₀) x}
  have op : IsOpen U := isOpen_interior
  have smn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))
  have atV : point t₀ v ∈ U := mem_interior_iff_mem_nhds.mpr
    (((tilt_smooth sm).of_le smn).eventually (by simp))
  have reg : ContDiffOn ℝ n (tilt q₀) U :=
    fun x hx => (show ContDiffAt ℝ n (tilt q₀) x from interior_subset hx).contDiffWithinAt
  have pre := op.preimage (point_smooth t₀).continuous
  have mem : v ∈ point t₀ ⁻¹' U := atV
  have bound := norm_iteratedFDerivWithin_comp_le (C := 4^11*ε^110) (D := 1+‖axes‖)
    reg ((point_smooth t₀).of_le smn).contDiffOn (le_refl (n : WithTop ℕ∞))
    op.uniqueDiffOn pre.uniqueDiffOn (mapsTo_preimage (point t₀) U) mem
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j op atV]
      refine (iterated_norm_of_cartesian_words (by positivity : 0 ≤ ε^110)
        (tilt_smooth sm) j (fun β hβ => small_tilt_word sm π hπ f compare β
          (hβ.trans_le (hj.trans hn)))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (hj.trans hn)) (by positivity))
    (fun j hj _ => by
      rw [iteratedFDerivWithin_of_isOpen j pre mem]
      exact point_bound _ _ j hj)
  rw [iteratedFDerivWithin_of_isOpen n pre mem] at bound
  apply bound.trans
  unfold tiltPrice
  rw [show ((11:ℕ).factorial : ℝ)*4^11*(1+‖axes‖)^11*ε^110 =
      ((11:ℕ).factorial : ℝ)*(4^11*ε^110)*(1+‖axes‖)^11 by ring]
  have fac : (n.factorial : ℝ) ≤ (11:ℕ).factorial := by exact_mod_cast Nat.factorial_le hn
  have ha : 1 ≤ 1+‖axes‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right fac (by positivity))
    (pow_le_pow_right₀ ha hn) (by positivity) (by positivity)

#print axioms tilt_entry_bound
end Lifted
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
