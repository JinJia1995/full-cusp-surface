import MHDFourCusp.TiltedLowerCoreSum
import MHDFourCusp.LowerMatrixPlan

/-!
# The lower normal multiplier on the central interval

Use the same height ν₀/ε and width Δ ε² as in the pressure chart.
Λ₀ denotes the threshold needed by the other terms. The extra threshold
for the tilted images is selected before choosing the strength and width.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp
open PressureEnergy (Fields)

def imageThreshold (Λ₀ A B R : ℝ) : ℝ := max Λ₀ (24*A*B*R)

/-- The same plan also meets the old central threshold. -/
theorem image_plan (G Λ₀ A B R : ℝ) {L H c : ℝ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hc : 0 < c) :
    ∃ ν₀ Δ, Plan G L H c (imageThreshold Λ₀ A B R) ν₀ Δ ∧
      Plan G L H c Λ₀ ν₀ Δ := by
  obtain ⟨ν₀,Δ,h⟩ := plan G (imageThreshold Λ₀ A B R) hL hH hc
  exact ⟨ν₀,Δ,h,h.compression,h.strength,h.width,
    (max_le_max (le_max_left Λ₀ (24*A*B*R)) le_rfl).trans h.central,h.small,h.tiny⟩

/-- No derivative in the argument below is estimated by the reciprocal
of the least spacing. The speed and slope assumptions imply smallness
of the multiplier itself, even when its central derivative is large. -/
theorem Plan.image_core
    {G L H c Λ₀ A B R ν₀ Δ ε : ℝ}
    (h : Plan G L H c (imageThreshold Λ₀ A B R) ν₀ Δ)
    (he : 0 < ε) (he₁ : ε ≤ 1)
    (f : Fields) (p : PressureEnergy.Point) (a : Fin 2 → ℝ)
    (hν : f.ν = ν₀/ε) (hcut : Profile f.cut (Δ*ε^2))
    (hx : |p (some 0)| ≤ Δ*ε^2)
    (hu : f.U p ∈ Ω) (haxis : ∀ j, PressureEnergy.axis (f.U p) j ≤ 2)
    (hk : ∀ i, |f.K p i| ≤ 1) {v : State} (hv : v ≠ 0) (hMv : f.M p v = 0)
    (hs : ∀ i : Fin 2, PressureEnergy.axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hA : ‖f.A p‖ ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R)
    {ι : Type} (I : Finset ι) (u : ι → ℝ) (Z E : ι → State)
    (hw : ∀ i ∈ I, 0 ≤ u i)
    {g r H₀ T S : ℝ} (hg : 0 < g) (hr : c*g*ε ≤ r)
    (hT : 0 ≤ T) (hHT : H₀ ≤ R*T)
    (hE : (∑ i ∈ I, (u i * ‖E i‖)^2) ≤ g^2 * B * (H₀ + S^2)) :
    f.lowerImageWork p a I u Z E ≤
      (g*f.m' p/2)*f.lowerNormalSum p a I u Z +
      (r/2)*T + (c*g*ε/2)*S^2 := by
  have hνp := div_pos h.strength he
  have hm : |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 := by
    rw [Fields.m, hν]
    exact PressureEnergy.small_cutoff hu haxis hk hv hMv hνp.le
      (hcut.bound _) (h.scale_small he he₁)
  have hd : f.m' p = ν₀/ε := by
    rw [Fields.m', hν, hcut.central _ hx, mul_one]
  have hprice : 24 * ‖f.A p‖ * B * R ≤ c * ε * f.m' p := by
    have hR₀ := zero_le_one.trans hR
    rw [hd, mul_assoc c, mul_div_cancel₀ _ he.ne']
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 24)) hB) hR₀).trans
      ((le_max_right Λ₀ _).trans ((le_max_left _ _).trans h.central))
  exact f.lower_image_core p a I u Z E hu hs ha hm hw hg
    (hd.symm ▸ hνp) hr hB hR hT hHT hE hprice

end MHDFourCusp.MHD.PressureWord.LowerMatrix
