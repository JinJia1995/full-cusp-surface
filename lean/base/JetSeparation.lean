import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Separation of two spatial derivatives by weighted scalar tests

A bounded weight preserves square integrability. If it is positive
almost everywhere, a vanishing weighted square forces the corresponding
component of the difference to vanish almost everywhere. We take a
finite family of coordinate functionals so that one exceptional null
set suffices for all components.
-/
namespace Cusp.Reg
open Filter MeasureTheory

theorem lp_separation {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Lp E 2 μ} {χ : X → ℝ} (hc : ∀ᵐ x ∂μ, 0 < χ x)
    (bounded : ∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C) (meas : Measurable χ)
    (zero : ∀ φ : E →L[ℝ] ℝ,
      (∫ x, (χ x * φ (U x - V x)) * φ (U x - V x) ∂μ) = 0) : U = V := by
  obtain ⟨C,hC⟩ := bounded
  have weight : MemLp χ ⊤ μ :=
    memLp_top_of_bound meas.aestronglyMeasurable C (Eventually.of_forall hC)
  have scalar (φ : E →L[ℝ] ℝ) : ∀ᵐ x ∂μ, φ (U x - V x) = 0 := by
    let g := fun x => φ (U x - V x)
    have hg : MemLp g 2 μ := φ.comp_memLp' ((Lp.memLp U).sub (Lp.memLp V))
    have hχ : MemLp (χ * g) 2 μ := hg.mul weight
    have nonneg : 0 ≤ᵐ[μ] (χ * g) * g := by
      filter_upwards [hc] with x hx
      change 0 ≤ χ x * g x * g x
      rw [mul_assoc]
      exact mul_nonneg hx.le (mul_self_nonneg _)
    have vanish := (integral_eq_zero_iff_of_nonneg_ae nonneg
      (hχ.integrable_mul hg)).mp (zero φ)
    filter_upwards [hc,vanish] with x hx hz
    change χ x * g x * g x = 0 at hz
    rw [mul_assoc] at hz
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx.ne')
  let b := Module.finBasis ℝ E
  let p := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have all : ∀ᵐ x ∂μ, ∀ i, p i (U x - V x) = 0 := ae_all_iff.mpr (fun i => scalar (p i))
  apply Lp.ext
  filter_upwards [all] with x hx
  apply sub_eq_zero.mp
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => hx i

end Cusp.Reg
