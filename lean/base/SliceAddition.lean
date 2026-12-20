import Cylinder
import CylinderMass

/-!
# Changing the reference in a slice integral

For each spatial word, write the difference from the fixed background
as the sum of the perturbation and the difference of the two references.
The sum of twice their squared norms dominates the new squared norm.
This gives both integrability and the numerical bound needed for a
common existence time.
-/
namespace Cusp.StripNorm
open Set Filter Chain SimpleWave Strip Entry Weights MeasureTheory
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {n : ℕ} {lo up : Point n} {R : ℝ}

theorem add_mass (ax : Axes e t a y θ l lo up R) (m : Measure (ℝ × Icc lo up))
    {g V base : D → E} {s B : ℝ}
    (sg : ContDiff ℝ ∞ g) (_sV : ContDiff ℝ ∞ V) (sb : ContDiff ℝ ∞ base)
    (finite₁ : Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) g V (ax.cylinder s z)) m)
    (small : (∫ z, spatialDensity e t (2*sob (n+1)+1) g V (ax.cylinder s z) ∂m) ≤ 1)
    (finite₂ : Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder s z)) m)
    (bound : (∫ z, spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder s z) ∂m) ≤ B) :
    Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) g base (ax.cylinder s z)) m ∧
    (∫ z, spatialDensity e t (2*sob (n+1)+1) g base (ax.cylinder s z) ∂m) ≤ 2*(1+max B 0) := by
  let N := 2*sob (n+1)+1
  let X := ax.cylinder s
  have major (z : ℝ × Icc lo up) : spatialDensity e t N g base (X z) ≤
      2*spatialDensity e t N g V (X z) + 2*spatialDensity e t N V base (X z) := by
    unfold spatialDensity
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro α _
    have tri := dist_triangle (mixed e α g (X z)) (mixed e α V (X z)) (mixed e α base (X z))
    simp only [dist_eq_norm] at tri
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    nlinarith only [sq,sq_nonneg (‖mixed e α g (X z) - mixed e α V (X z)‖ -
      ‖mixed e α V (X z) - mixed e α base (X z)‖)]
  have control := (finite₁.const_mul 2).add (finite₂.const_mul 2)
  have cont : Continuous (fun z => spatialDensity e t N g base (X z)) :=
    (density_continuous _ _ _ _ _ sg sb).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have finite : Integrable (fun z => spatialDensity e t N g base (X z)) m := by
    refine control.mono' cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (spatialDensity_nonneg _ _ _ _ _ _)]
    exact major z
  refine ⟨finite,(integral_mono finite control major).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (finite₁.const_mul 2) (finite₂.const_mul 2),
    integral_const_mul,integral_const_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add small (bound.trans (le_max_left _ _))) (by positivity)

end Cusp.StripNorm
