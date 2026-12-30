import MHDFourCusp.PrefixLowerAmplitude

/-! Convert the raw direct energy once; do not spend another ε⁻²
on either of the two lower-volume coefficients. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureEnergy (Box)
open PressureRows (Chart)
open Hierarchy (weighted waveDamping augmented direct)
open Top (μ)

theorem lower_clock_prices {b : Box} {f : Chart} {ψ : ℝ → ℝ}
    {ν c t ε K F₉ F₁ : ℝ} {N : ℕ}
    (he : 0 < ε) (hm : 0 < μ b f t) (h₉ : 0 ≤ F₉) (h₁ : 0 ≤ F₁)
    (hD : ε^2 * direct b f N t ≤ K * augmented b f ψ ν N t)
    (hl : volume b f ψ ν N t ≤
      1/2 * weighted b f (Hierarchy.lower N) (waveDamping b f ψ ν c) t +
        (F₉/ε * ρ (μ b f t) + F₁/ε^5 * (μ b f t) ^ (-(1:ℝ)/2)) *
          direct b f N t) :
    volume b f ψ ν N t ≤
      1/2 * weighted b f (Hierarchy.lower N) (waveDamping b f ψ ν c) t +
        (K*F₉/ε^3 * (μ b f t) ^ (-(9:ℝ)/10) +
          K*F₁/ε^7 * (μ b f t) ^ (-(1:ℝ)/2)) * augmented b f ψ ν N t := by
  let A := F₉/ε * ρ (μ b f t) + F₁/ε^5 * (μ b f t) ^ (-(1:ℝ)/2)
  have hA : 0 ≤ A := add_nonneg
    (mul_nonneg (div_nonneg h₉ he.le) ((Real.rpow_pos_of_pos hm _).le))
    (mul_nonneg (div_nonneg h₁ (pow_nonneg he.le 5)) ((Real.rpow_pos_of_pos hm _).le))
  have hRaw : direct b f N t ≤ K * augmented b f ψ ν N t / ε^2 := by
    apply (le_div_iff₀ (pow_pos he 2)).mpr
    simpa only [mul_comm (direct b f N t)] using hD
  refine hl.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hRaw hA).trans_eq ?_) _)
  unfold A ρ
  field_simp [he.ne'] <;> ring

end MHDFourCusp.MHD.PressureWord.LowerTest

#print axioms MHDFourCusp.MHD.PressureWord.LowerTest.lower_clock_prices
