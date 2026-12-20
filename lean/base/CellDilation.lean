import Cell
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation of a closed cell about a point of the cell

For a nonnegative integrand the mass in the dilated cell is bounded
by the original mass. The center can lie on any face of the cell.
-/
namespace Cusp.Cell
open Strip Set MeasureTheory
open scoped Pointwise

variable {n : ℕ} {a b : Point n}

/-- The factor in front of the integral is the volume ratio. -/
theorem dilation_integral (x : Icc a b) (F : Point n → ℝ) (hF : Continuous F)
    (hpos : ∀ y, 0 ≤ F y) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    s^(n+1) * (∫ z : Icc a b, F ((1-s) • x.val + s • z.val) ∂cellVolume a b) ≤
      ∫ z : Icc a b, F z.val ∂cellVolume a b := by
  let v := (1-s) • x.val
  have sub : (fun w => v + w) '' (s • Icc a b) ⊆ Icc a b := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (convex_Icc (𝕜 := ℝ) a b) x.property hy (sub_nonneg.mpr hu) hs.le
      (sub_add_cancel _ _)
  have trans := (measurePreserving_add_left volume v).setIntegral_image_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding F (s • Icc a b)
  have scale := Measure.setIntegral_comp_smul_of_pos volume (fun w => F (v+w)) (Icc a b) hs
  have hd : Module.finrank ℝ (Point n) = n+1 := by
    exact (Module.finrank_pi (ι := Fin (n+1)) ℝ).trans (Fintype.card_fin _)
  rw [hd, smul_eq_mul] at scale
  unfold cellVolume
  rw [integral_subtype_comap measurableSet_Icc (fun z => F (v + s • z)),
    integral_subtype_comap measurableSet_Icc F, scale, mul_inv_cancel_left₀ (pow_ne_zero _ hs.ne'),
    ← trans]
  exact setIntegral_mono_set hF.integrableOn_Icc (ae_of_all _ hpos) sub.eventuallyLE

end Cusp.Cell
