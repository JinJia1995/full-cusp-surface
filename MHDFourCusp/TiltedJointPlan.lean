import MHDFourCusp.TiltedLowerCorePlan

/-!
# One multiplier for all the lower sources

Choose the height using the largest of the squared input bounds.
After fixing the height, the width may be decreased to control the
undifferentiated multiplier in the background. No upper bound for
the physical derivative of this multiplier is used in its place.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp
open PressureEnergy (Fields)

/-- B bounds the coefficient input. C bounds each of the two
remaining squared row inputs. The latter may each use one eighth
of normal dissipation and one eighth of compression. -/
def jointThreshold (Λ A B C R : ℝ) :=
  max (imageThreshold Λ A B R) (384*A*C*R)

variable {G L H c Λ A B C R ν₀ Δ δ ε : ℝ}

theorem joint_plan (G Λ A B C R : ℝ) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hc : 0 < c) (hδ : 0 < δ) :
    ∃ ν₀ Δ, Plan G L H c (jointThreshold Λ A B C R) ν₀ Δ ∧ 2*ν₀*Δ ≤ δ := by
  obtain ⟨v,w,h⟩ := plan G (jointThreshold Λ A B C R) hL hH hc
  have hv : 0 < 2*v := mul_pos (by norm_num) h.strength
  let d := min w (δ/(2*v))
  have hd : 0 < d := lt_min h.width (div_pos hδ hv)
  have hl : d ≤ w := min_le_left _ _
  have hH₀ := zero_le_one.trans hH
  have hL₀ := zero_le_one.trans hL
  have hv₀ := h.strength.le
  exact ⟨v,d,⟨h.compression,h.strength,hd,h.central,
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 48*H*L^3*v)).trans h.small,
    (mul_le_mul_of_nonneg_left hl hv₀).trans h.tiny⟩,
    (le_div_iff₀' hv).mp (min_le_right _ _)⟩

theorem Plan.coefficient_plan (h : Plan G L H c (jointThreshold Λ A B C R) ν₀ Δ) :
    Plan G L H c (imageThreshold Λ A B R) ν₀ Δ :=
  ⟨h.compression,h.strength,h.width,
    (max_le_max (le_max_left _ _) le_rfl).trans h.central,h.small,h.tiny⟩

theorem Plan.multiplier_amplitude (h : Plan G L H c Λ ν₀ Δ)
    (f : Fields) (p : PressureEnergy.Point) (he : 0 < ε) (hν : f.ν = ν₀/ε)
    (hcut : Profile f.cut (Δ*ε^2)) (hδ : 2*ν₀*Δ ≤ δ) :
    |f.m p| ≤ δ * ε := by
  have hv := div_pos h.strength he
  rw [Fields.m,hν,abs_mul,abs_of_pos hv]
  calc
    _ ≤ ν₀/ε * (2*(Δ*ε^2)) := mul_le_mul_of_nonneg_left (hcut.bound _) hv.le
    _ = 2*ν₀*Δ*ε := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ he.le

theorem Plan.row_eighth (h : Plan G L H c (jointThreshold Λ A B C R) ν₀ Δ)
    (f : Fields) (p : PressureEnergy.Point) (he : 0 < ε) (hν : f.ν = ν₀/ε)
    (hcut : Profile f.cut (Δ*ε^2)) (hx : |p (some 0)| ≤ Δ*ε^2)
    (hA : ‖f.A p‖ ≤ A) (hR : 0 ≤ R) :
    0 < f.m' p ∧ ∀ D : ℝ, 0 ≤ D → D ≤ C →
      6*‖f.A p‖*D*R ≤ (1/8 : ℝ)*(1/8)*c*ε*f.m' p := by
  rw [Fields.m',hν,hcut.central _ hx,mul_one]
  refine ⟨div_pos h.strength he,?_⟩
  intro D hD hDC
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hbig : 384*A*C*R ≤ c*ν₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans h.central)
  have hh : 384*‖f.A p‖*D*R ≤ 384*A*C*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hA (by norm_num)) hDC hD (by positivity)) hR
  rw [mul_assoc _ ε, mul_div_cancel₀ _ he.ne']
  linarith only [hh,hbig]

end MHDFourCusp.MHD.PressureWord.LowerMatrix
#print axioms MHDFourCusp.MHD.PressureWord.LowerMatrix.joint_plan
#print axioms MHDFourCusp.MHD.PressureWord.LowerMatrix.Plan.row_eighth
