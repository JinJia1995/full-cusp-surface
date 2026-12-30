import MHDFourCusp.TiltedMovingCurl
import MHDFourCusp.TiltedMovingJets

/-!
# Symmetry of the derivative of the physical row on the terminal graph

This is a one-sided limit. The pressure potential is differentiated
twice on the open side only. The physical row still contains the
multiplier term Jσ during this passage.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Eigen Args)
open Roof (slab below follow angle_in)
open scoped ContDiff

namespace Roof

variable {T q : Angles → ℝ} {Φ : X → ℝ} {F : X → Q} {A : Q → X →L[ℝ] ℝ}
  {a b τ B : ℝ}

theorem row_symmetry (hτ : 0 < τ) (lo : ∀ y, τ < T y) (g : Continuous T)
    (inside : ∀ y, q y ∈ Ioo a b)
    (pot : ∀ x ∈ below T a b, ContDiffAt ℝ ∞ Φ x)
    (step : ∀ x ∈ below T a b, HasFDerivAt Φ (A (F x)) x)
    (sm : ∀ x ∈ below T a b, ContDiffAt ℝ ∞ F x)
    (pay : ∀ x ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j F x‖ ≤ B)
    (z : Angles) (smooth : ContDiffAt ℝ ∞ A (follow T q F z)) (v w : X) :
    let D := fderiv ℝ A (follow T q F z)
    let L := follow T q (fderiv ℝ F) z
    D (L v) w = D (L w) v := by
  intro D L
  have op : IsOpen (below T a b) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((open_slab _ _).preimage continuous_snd))
  have first (x) (hx : x ∈ below T a b) : ‖fderiv ℝ F x‖ ≤ B := by
    have h := pay x hx (0+1) (by decide)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at h
  have mem : sectionAt q z ∈ slab a b := inside z
  have lim := (uniform hτ lo sm first).1.tendsto_at mem
  have jets := (follow_limits hτ lo inside sm pay z).1
  have along := (smooth.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp lim
  have live := Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)
  have reg := lim.eventually ((smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by decide))
  have app : Continuous (fun y : (Q →L[ℝ] X →L[ℝ] ℝ) × Q => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  have applied (u : X) :=
    app.continuousAt.tendsto.comp (along.prodMk_nhds (jets.eval_const u))
  refine tendsto_nhds_unique ((applied v).eval_const w) (((applied w).eval_const v).congr' ?_)
  filter_upwards [live,reg] with r hr ha
  let x := inset T r (sectionAt q z)
  have hx : x ∈ below T a b := inset_mem lo hr mem
  have eq : fderiv ℝ Φ =ᶠ[𝓝 x] A ∘ F :=
    eventually_of_mem (op.mem_nhds hx) fun y hy => (step y hy).fderiv
  have d : fderiv ℝ (fderiv ℝ Φ) x = (fderiv ℝ A (F x)).comp (fderiv ℝ F x) :=
    eq.fderiv_eq.trans (fderiv_comp x (ha.differentiableAt le_rfl)
      ((sm x hx).differentiableAt (by simp)))
  have symm := (pot x hx).isSymmSndFDerivAt (by
    rw [show minSmoothness ℝ 2 = 2 by simp]
    exact WithTop.coe_le_coe.mpr le_top) w v
  rw [d] at symm
  exact symm

end Roof

namespace Lifted

def readSpacing : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Angles).comp (Frame.G (Fin 2) State)

def readArgs : Q →L[ℝ] Args :=
  (ContinuousLinearMap.fst ℝ State _).prod readTilt

variable {e : Eigen} {f : Q}

theorem row_b (reg : (symbols e).RegularAt f) (u : Q) :
    fderiv ℝ (row e) f u ea = u.2.1.1 := by
  have d := ((ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp f
    ((row_smooth reg).differentiableAt (by simp)).hasFDerivAt)
  have eq : (ContinuousLinearMap.apply ℝ ℝ ea) ∘ row e = readSpacing := by
    funext x
    change _ * (0:ℝ) + x.2.1.1 * 1 + x.2.1.2 0 * 0 + x.2.1.2 1 * 0 = x.2.1.1
    simp
  rw [eq] at d
  exact DFunLike.congr_fun (d.unique readSpacing.hasFDerivAt) u

theorem row_angle (reg : (symbols e).RegularAt f) (u : Q) (v : Angles) :
    fderiv ℝ (row e) f u (angle_in v) = Roof.rowAt v u.2.1.2 := by
  have d := ((ContinuousLinearMap.apply ℝ ℝ (angle_in v)).hasFDerivAt.comp f
    ((row_smooth reg).differentiableAt (by simp)).hasFDerivAt)
  have eq : (ContinuousLinearMap.apply ℝ ℝ (angle_in v)) ∘ row e = (Roof.rowAt v).comp readTilt := by
    funext x
    change _ * (0:ℝ) + x.2.1.1 * 0 + x.2.1.2 0 * v 0 + x.2.1.2 1 * v 1 =
      Roof.rowAt v x.2.1.2
    rw [Roof.rowAt_eval]
    simp
  rw [eq] at d
  exact DFunLike.congr_fun (d.unique ((Roof.rowAt v).comp readTilt).hasFDerivAt) u

/-- Both factors of the product rule for the multiplier cancel here,
and only here. -/
theorem row_t (reg : (symbols e).RegularAt f) (hf : f.2.1.1 = 0)
    {u : Q} (hu : u.2.1.1 = 0) :
    fderiv ℝ (row e) f u et = fderiv ℝ e.speed (pressureArgs f) (pressureArgs u) := by
  have d := ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp f
    ((row_smooth reg).differentiableAt (by simp)).hasFDerivAt)
  let σ := fun z : Q => ((symbols e).coeff z).σ
  have eq : (ContinuousLinearMap.apply ℝ ℝ et) ∘ row e =
      fun z => e.speed (readArgs z) - readSpacing z * σ z := by
    funext x
    change (e.speed (readArgs x) - readSpacing x * σ x) * 1 + x.2.1.1 * 0 +
      x.2.1.2 0 * 0 + x.2.1.2 1 * 0 = _
    simp
  have speed : DifferentiableAt ℝ e.speed (readArgs f) := reg.Λ.differentiableAt (by simp)
  have shift : DifferentiableAt ℝ σ f := reg.smooth.σ.differentiableAt (by simp)
  rw [eq] at d
  have direct := (speed.hasFDerivAt.comp f readArgs.hasFDerivAt).sub
    (readSpacing.hasFDerivAt.mul shift.hasFDerivAt)
  have out := DFunLike.congr_fun (d.unique direct) u
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] at out
  change readSpacing f = 0 at hf
  change readSpacing u = 0 at hu
  simpa only [hf,hu,zero_mul,mul_zero,add_zero,sub_zero] using out

end Lifted

#print axioms Roof.row_symmetry
#print axioms Lifted.row_t
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
