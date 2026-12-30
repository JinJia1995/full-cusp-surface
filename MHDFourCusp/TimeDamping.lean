import MHDFourCusp.GraphCurrent
import MHDFourCusp.RegularReference

/-!
# Integrating the principal coefficient in physical time

The weight depends on t alone, even though the upper surface is a
graph. This allows the logarithmic bound to be used at every point
without comparing the suprema on two dissimilar slices.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy RegularCost
open PressureRows (HasD D)
open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {G : ℝ → ℝ} {F : Flux} {x : Point} {s : ℝ} {b : Box}

def damp (G : ℝ → ℝ) (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t, G u))

theorem damp_pos (G : ℝ → ℝ) (t : ℝ) : 0 < damp G t := Real.exp_pos _

@[simp] theorem damp_zero (G : ℝ → ℝ) : damp G 0 = 1 := by simp [damp]

theorem damp_D (hg : Continuous G) (t : ℝ) :
    HasDerivAt (damp G) (damp G t * -G t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).neg.exp

theorem damp_smooth (hg : Continuous G) : ContDiff ℝ 1 (damp G) := by
  have hd : Differentiable ℝ (damp G) := fun t => (damp_D hg t).differentiableAt
  rw [contDiff_one_iff_deriv]
  refine ⟨hd,?_⟩
  rw [show deriv (damp G) = fun t => damp G t * -G t by
    exact funext fun t => (damp_D hg t).deriv]
  exact hd.continuous.mul hg.neg

def weighted (G : ℝ → ℝ) (F : Flux) : Flux := fun j x => damp G (clock x) * F j x

theorem weight_smooth (hg : Continuous G) (hf : ∀ j, ContDiffAt ℝ 1 (F j) x) (j) :
    ContDiffAt ℝ 1 (weighted G F j) x :=
  ((damp_smooth hg).comp clock.contDiff).contDiffAt.mul (hf j)

theorem weight_periodic (G : ℝ → ℝ) (hp : ∀ i, Function.Periodic (F (.y i)) (b.shift i))
    (i : Fin 2) : Function.Periodic (weighted G F (.y i)) (b.shift i) := by
  intro x
  have h : clock (b.shift i) = 0 := by simp [Box.shift]
  unfold weighted
  rw [map_add,h,add_zero,hp i]

theorem weight_diagonal (hg : Continuous G) (hf : ∀ j, DifferentiableAt ℝ (F j) x)
    (j : Dir) :
    diagonal (weighted G F) j x =
      clock (vec j) * (damp G (clock x) * -G (clock x)) * F j x +
      damp G (clock x) * diagonal F j x := by
  have h := chainD (lin x (vec j) clock) (damp_D hg (clock x)).differentiableAt
  rw [(damp_D hg (clock x)).deriv] at h
  exact (mulD h (HasD.eval (hf j) (vec j))).value

theorem weight_div (hg : Continuous G) (hf : ∀ j, DifferentiableAt ℝ (F j) x) :
    totalDiv (weighted G F) x =
      damp G (clock x) * (totalDiv F x - G (clock x) * F .t x) := by
  simp only [totalDiv,spaceDiv,weight_diagonal hg hf,clock_t,clock_a,clock_y,zero_mul,
    zero_add,← Finset.mul_sum]
  ring

theorem weight_nonpos (hg : Continuous G) (hf : ∀ j, DifferentiableAt ℝ (F j) x)
    (h : totalDiv F x ≤ G (clock x)*F .t x) :
    totalDiv (weighted G F) x ≤ 0 := by
  rw [weight_div hg hf]
  exact mul_nonpos_of_nonneg_of_nonpos (damp_pos _ _).le (sub_nonpos.mpr h)

theorem uniform_damping {B L : ℝ} (hb : 0 < B) (hl : 0 < L) :
    ∃ n : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ : Family → ℝ, (∀ i, 0 ≤ τ i ∧ τ i ≤ L/ε) →
      ∀ t ∈ Icc (0:ℝ) (L/ε), ε^n ≤ damp (majorant ε B τ) t := by
  obtain ⟨n,hn⟩ := gronwall hl hb
  refine ⟨n,?_⟩
  filter_upwards [self_mem_nhdsWithin,hn] with ε he h τ ht t h'
  have he' : 0 < ε := he
  have h₀ := h τ ht 0 t le_rfl h'.1 h'.2 (majorant ε B τ)
    ((majorant_continuous he' _ _).intervalIntegrable _ _) (fun _ _ => le_rfl)
  rw [damp,Real.exp_neg]
  exact (le_inv_comm₀ (pow_pos he' _) (Real.exp_pos _)).mpr h₀

end MHDFourCusp.MHD.CartesianEnergy
end
