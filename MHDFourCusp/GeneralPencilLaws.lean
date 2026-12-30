import MHDFourCusp.GeneralPencilSpeed

/-!
# The contact derivative identities for a variable speed
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Args)
open scoped ContDiff

variable {T q P : Angles → ℝ} {J : X → ℝ} {F : X → Q} {K : X → Angles}
    {ε k : ℝ}

private theorem contact_scalar_time {t : ℝ} (he : 0 < ε) (ht : t < 0) (v : ℝ) :
    (-t)⁻¹ * v = ε^29 * ((-(ε⁻¹*t))⁻¹ * ((ε^30)⁻¹*v)) := by
  have h := ht.ne
  field_simp
  ring

private theorem contact_scalar_label {j s v L T₁ m : ℝ} (he : 0 < ε) (hj : 0 < j)
    (time : T₁ = ε^29*m) (law : T₁ * s + v + L*j = 0) :
    L = ε^29 * ((-j)⁻¹ * (s*m+ε*((ε^30)⁻¹*v))) := by
  have eq : L = (-j)⁻¹ * (T₁*s+v) := by
    rw [eq_inv_mul_iff_mul_eq₀ (neg_ne_zero.mpr hj.ne')]
    linarith only [law]
  rw [eq,time]
  field_simp
  ring

private theorem contact_scalar_place {X₁ T₁ v s m : ℝ} (he : 0 < ε)
    (time : T₁ = ε^29*m) (law : X₁ = s*T₁+v) :
    X₁ = ε^29 * (s*m+ε*((ε^30)⁻¹*v)) := by
  rw [law,time]
  field_simp
  ring

theorem laws_at (p : SpeedPatch) (he : 0 < ε) (hk : 0 < k)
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
      p.speed (pressureArgs (follow T q F z)) * fderiv ℝ T z e +
        rowAt e (follow T q K z)) :
    let f := sample ε T q F J K
    fderiv ℝ T = (fun z => ε^29 • timeSlope (f z)) ∧
    fderiv ℝ q = (fun z => ε^29 • labelSlope (f z)) ∧
    fderiv ℝ P = (fun z => ε^29 • placeRate p (f z)) := by
  intro f
  have time (z e : Angles) : fderiv ℝ T z e = ε^29 * timeSlope (f z) e := by
    rw [(system z).2.1]
    let L := follow T q (fderiv ℝ J) z
    let K₁ := follow T q (fderiv ℝ K) z ea
    change (-(L et))⁻¹ * L (angle_in e) =
      ε^29 * ((-(ε⁻¹*L et))⁻¹ * rowAt ((ε^30)⁻¹ • K₁) e)
    have eq : L (angle_in e) = rowAt e K₁ := (curl z e).1
    rw [eq,rowAt_symm _ e,map_smul,smul_eq_mul]
    exact contact_scalar_time he (fall z) _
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
    exact contact_scalar_label he (hk.trans_le (system z).1) (time z e) ((system z).2.2 e)
  · funext z
    apply ContinuousLinearMap.ext
    intro e
    change fderiv ℝ P z e = ε^29 *
      (p.speed (pressureArgs (follow T q F z)) * timeSlope (f z) e +
        ε*rowAt ((ε^30)⁻¹ • follow T q K z) e)
    rw [rowAt_symm _ e,map_smul,smul_eq_mul]
    exact contact_scalar_place he (time z e) (pos z e)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.laws_at
