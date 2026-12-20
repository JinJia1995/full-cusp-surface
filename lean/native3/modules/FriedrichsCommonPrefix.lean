import FriedrichsSymmetricExit
import FriedrichsOpenEnergyBarrier

namespace Cusp.LocalConstruction
open Set

variable {Y S : Type*} [NormedAddCommGroup Y]

/-- Uniform closeness on a common interval from an energy on each
honest prefix. The energy may be built independently on different
prefixes; no compatibility of its chosen primitives is needed. -/
theorem common_symmetric_window_of_prefix_energy
    (U : S → ℝ → Y) {R C B E₀ D : ℝ}
    (hCR : C < R) (hE : E₀ < B) (hD : 0 ≤ D)
    (hi : ∀ s, ‖U s 0‖ < R)
    (hU : ∀ s, ContinuousOn (U s) (Ioo (-1) 1))
    (hpre : ∀ s a, 0 < a → a ≤ 1 →
      (∀ t ∈ Ioo (-a) a, ‖U s t‖ < R) →
      ∃ energy : ℝ → ℝ, energy 0 ≤ E₀ ∧
        (∀ t ∈ Ioo (-a) a, DifferentiableAt ℝ energy t) ∧
        (∀ t ∈ Ioo (-a) a, energy t < B → |deriv energy t| ≤ D) ∧
        (∀ t ∈ Ioo (-a) a, energy t < B → ‖U s t‖ ≤ C)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ E₀ + D*τ < B ∧ ∀ s t, t ∈ Ioo (-τ) τ → ‖U s t‖ ≤ C := by
  let τ := min (1/2 : ℝ) ((B-E₀)/(D+1))
  have hτ₁ : 0 < τ := lt_min (by norm_num) (div_pos (sub_pos.mpr hE) (by linarith))
  have hτ₂ : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hτe : D*τ < B-E₀ := by
    have hh : (D+1)*τ ≤ B-E₀ := by
      have h₁ := mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℝ) ((B-E₀)/(D+1)))
        (show 0 ≤ D+1 by linarith)
      exact (h₁.trans_eq (mul_div_cancel₀ _ (by linarith : D+1 ≠ 0)))
    nlinarith only [hh, hτ₁]
  have hsmall t (ht : |t| ≤ τ) : E₀ + D*|t| < B := by
    have h := mul_le_mul_of_nonneg_left ht hD
    linarith
  have hpref s a (ha : 0 < a) (haτ : a ≤ τ)
      (hinside : ∀ t ∈ Ioo (-a) a, ‖U s t‖ < R) :
      ∀ t ∈ Ioo (-a) a, ‖U s t‖ ≤ C := by
    obtain ⟨e, he₀, hed, hes, heU⟩ := hpre s a ha (haτ.trans hτ₂) hinside
    intro t ht
    refine heU t ht (energy_lt_barrier_on_symmetric_prefix e hD hed hes t ht ?_)
    exact (add_le_add_right he₀ _).trans_lt (hsmall t ((abs_lt.mpr ht).le.trans haτ))
  have hτU s : ContinuousOn (U s) (Ioo (-τ) τ) :=
    (hU s).mono (fun _ hx => ⟨by linarith [hx.1], hx.2.trans_le hτ₂⟩)
  refine ⟨τ,hτ₁,hτ₂,by linarith,fun s => hpref s τ hτ₁ le_rfl ?_⟩
  exact symmetric_prefix_prevents_exit (U s) hCR (hi s) (hτU s) (hpref s)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.common_symmetric_window_of_prefix_energy
