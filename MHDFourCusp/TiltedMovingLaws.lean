import MHDFourCusp.TiltedMovingSpeed

/-!
# Stationarity and the exact two triangular equations

Differentiation takes place at the trace of the physical gradient.
The first equation contains the rate J_t and no derivative of q.
The second contains J_bb times the derivative of q and J_tb times
the already determined derivative of T.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open Collar (fixedEigen)
open scoped ContDiff

variable {T q P : Angles → ℝ} {J : X → ℝ} {F : X → Q} {K : X → Angles}
    {ε a b τ B k : ℝ} {i : Family}

theorem trajectory_apply (g : Differentiable ℝ T) (l : Differentiable ℝ q) (z e : Angles) :
    fderiv ℝ (trajectory T q) z e = fderiv ℝ T z e • et + angle_in e +
      fderiv ℝ q z e • ea := by
  have d : HasFDerivAt (trajectory T q)
      ((fderiv ℝ T z).prod ((ContinuousLinearMap.id ℝ Angles).prod (fderiv ℝ q z))) z :=
    (g z).hasFDerivAt.prodMk ((hasFDerivAt_id _).prodMk (l z).hasFDerivAt)
  rw [d.fderiv]
  change ((fderiv ℝ T z e,e,fderiv ℝ q z e) : X) =
    _ • et + ((0,e,0) : X) + _ • ea
  simp [et,ea]

theorem triangular (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (g : ContDiff ℝ 1 T) (l : ContDiff ℝ 1 q)
    (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ J v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j J v‖ ≤ B)
    (good : ∀ x ∈ slab a b, 0 ≤ terminal T J x)
    (zero : ∀ z, terminal T J (z,q z) = 0)
    (bend : ∀ z, k ≤ fderiv ℝ (normal (terminal T (fderiv ℝ J))) (z,q z) (0,1))
    (fall : ∀ z, follow T q (fderiv ℝ J) z et < 0) (z : Angles) :
    let H := follow T q (fderiv ℝ (fderiv ℝ J)) z
    k ≤ H ea ea ∧ fderiv ℝ T z = angle_derivative (follow T q (fderiv ℝ J) z) ∧
      ∀ e : Angles, fderiv ℝ T z e * H et ea + H (angle_in e) ea +
        fderiv ℝ q z e * H ea ea = 0 := by
  intro H
  have sd (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ J) v :=
    (sm _ hv).fderiv_right (by simp)
  have payD (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ J) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact pay v hv _ (Nat.succ_le_succ hj)
  have first (v) (hv : v ∈ below T a b) := payD v hv 0 (by decide)
  have second (v) (hv : v ∈ below T a b) := payD v hv (0+1) (by decide)
  have third (v) (hv : v ∈ below T a b) := payD v hv (0+1+1) le_rfl
  simp_rw [norm_iteratedFDeriv_zero] at first
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at second third
  have crit (y) := critical_point (L := terminal T (fderiv ℝ J)) (g.differentiable le_rfl)
    (fun _ hx => terminal_deriv hτ lo g sm first second hx)
    good (show (y,q y) ∈ slab a b from inside y) (zero y) (fall y)
  have mem : (z,q z) ∈ slab a b := inside z
  refine ⟨?_,(crit z).2,?_⟩
  · have der := terminal_deriv hτ lo g sd second third mem
    have d := (ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp (z,q z) der
    have curve := bend z
    rw [show normal (terminal T (fderiv ℝ J)) =
      (ContinuousLinearMap.apply ℝ ℝ ea) ∘ terminal T (fderiv ℝ J) from rfl,d.fderiv] at curve
    change k ≤ H (fderiv ℝ (graph T) (z,q z) (0,1)) ea at curve
    rw [graph_apply (g.differentiable le_rfl)] at curve
    simp only [map_zero] at curve
    exact curve
  · intro e
    have station : (ContinuousLinearMap.apply ℝ ℝ ea) ∘ follow T q (fderiv ℝ J) =
        fun _ => (0:ℝ) := funext (fun y => (crit y).1)
    have reg := follow_smooth (n := 1) hτ lo g l inside sd payD
    have der := (ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp z
      ((reg.differentiable le_rfl z).hasFDerivAt)
    rw [station,follow_deriv hτ lo g l inside sd payD] at der
    have law := DFunLike.congr_fun (der.unique (hasFDerivAt_const _ _)) e
    change H (fderiv ℝ (trajectory T q) z e) ea = 0 at law
    rw [trajectory_apply (g.differentiable le_rfl) (l.differentiable le_rfl)] at law
    simpa only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul] using law

private theorem scalar_time {t : ℝ} (he : 0 < ε) (ht : t < 0) (v : ℝ) :
    (-t)⁻¹ * v = ε^29 * ((-(ε⁻¹*t))⁻¹ * ((ε^30)⁻¹*v)) := by
  have h := ht.ne
  field_simp
  ring

private theorem scalar_label {j s v L T₁ m : ℝ} (he : 0 < ε) (hj : 0 < j)
    (time : T₁ = ε^29*m) (law : T₁ * s + v + L*j = 0) :
    L = ε^29 * ((-j)⁻¹ * (s*m+ε*((ε^30)⁻¹*v))) := by
  have eq : L = (-j)⁻¹ * (T₁*s+v) := by
    rw [eq_inv_mul_iff_mul_eq₀ (neg_ne_zero.mpr hj.ne')]
    linarith only [law]
  rw [eq,time]
  field_simp
  ring

private theorem scalar_place {X₁ T₁ v s m : ℝ} (he : 0 < ε)
    (time : T₁ = ε^29*m) (law : X₁ = s*T₁+v) :
    X₁ = ε^29 * (s*m+ε*((ε^30)⁻¹*v)) := by
  rw [law,time]
  field_simp
  ring

theorem rowAt_symm (u v : Angles) : rowAt u v = rowAt v u := by
  simp only [rowAt_eval]
  ring

theorem laws (he : 0 < ε) (hk : 0 < k)
    (fall : ∀ z, follow T q (fderiv ℝ J) z et < 0)
    (system : ∀ z, let H := follow T q (fderiv ℝ (fderiv ℝ J)) z
      k ≤ H ea ea ∧ fderiv ℝ T z = angle_derivative (follow T q (fderiv ℝ J) z) ∧
        ∀ e : Angles, fderiv ℝ T z e * H et ea + H (angle_in e) ea +
          fderiv ℝ q z e * H ea ea = 0)
    (curl : ∀ z e : Angles,
      follow T q (fderiv ℝ J) z (angle_in e) = rowAt e (follow T q (fderiv ℝ K) z ea) ∧
      follow T q (fderiv ℝ (fderiv ℝ J)) z (angle_in e) ea =
        rowAt e (follow T q (fderiv ℝ (fderiv ℝ K)) z ea ea))
    (pos : ∀ z e : Angles, fderiv ℝ P z e =
      (fixedEigen i).speed (pressureArgs (follow T q F z)) * fderiv ℝ T z e +
        rowAt e (follow T q K z)) :
    let f := sample ε T q F J K
    fderiv ℝ T = (fun z => ε^29 • timeSlope (f z)) ∧
    fderiv ℝ q = (fun z => ε^29 • labelSlope (f z)) ∧
    fderiv ℝ P = (fun z => ε^29 • placeSlope i (f z)) := by
  intro f
  have time (z e : Angles) : fderiv ℝ T z e = ε^29 * timeSlope (f z) e := by
    rw [(system z).2.1]
    let L := follow T q (fderiv ℝ J) z
    let K₁ := follow T q (fderiv ℝ K) z ea
    change (-(L et))⁻¹ * L (angle_in e) =
      ε^29 * ((-(ε⁻¹*L et))⁻¹ * rowAt ((ε^30)⁻¹ • K₁) e)
    have eq : L (angle_in e) = rowAt e K₁ := (curl z e).1
    rw [eq,rowAt_symm _ e,map_smul,smul_eq_mul]
    exact scalar_time he (fall z) _
  refine ⟨funext (fun z => ContinuousLinearMap.ext (time z)),?_,?_⟩
  · funext z
    apply ContinuousLinearMap.ext
    intro e
    let H := follow T q (fderiv ℝ (fderiv ℝ J)) z
    let K₂ := follow T q (fderiv ℝ (fderiv ℝ K)) z ea ea
    change fderiv ℝ q z e =
      ε^29 * ((-H ea ea)⁻¹ * (H et ea * timeSlope (f z) e + ε*rowAt ((ε^30)⁻¹ • K₂) e))
    rw [rowAt_symm _ e,map_smul,smul_eq_mul]
    have obs : H (angle_in e) ea = rowAt e K₂ := (curl z e).2
    rw [← obs]
    exact scalar_label he (hk.trans_le (system z).1) (time z e) ((system z).2.2 e)
  · funext z
    apply ContinuousLinearMap.ext
    intro e
    change fderiv ℝ P z e = ε^29 *
      ((fixedEigen i).speed (pressureArgs (follow T q F z)) * timeSlope (f z) e +
        ε*rowAt ((ε^30)⁻¹ • follow T q K z) e)
    rw [rowAt_symm _ e,map_smul,smul_eq_mul]
    exact scalar_place he (time z e) (pos z e)

#print axioms triangular
#print axioms laws
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
