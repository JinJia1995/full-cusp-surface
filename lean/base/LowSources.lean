import LowMass
import LowCost

/-!
# Adding the coefficient terms to the lower order source estimate

Only the signed sum of the other terms is left in the pointwise
hypothesis. The coefficient W is paid out of the volume allowance,
and the mixed term with coefficient a out of the central allowance.
-/
namespace Cusp.StripNorm
open MeasureTheory LowTest
noncomputable section
variable {κ Ω T E ι : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Coercive.Family T E}
  {m : Measure Ω} {t : κ} {d N : ℕ} {ρ ν c₀ A₀ G₀ δ D₀ U₁ W₁ a W : ℝ}
  {v : Ω → Columns f (List κ)}

structure OtherSources (m : Measure Ω) (d N : ℕ) (t : κ)
    (ρ A G U₁ W₁ : ℝ) (v : Ω → Columns f (List κ)) where
  u : Ω → ℝ
  rest : Ω → ℝ
  point : ∀ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (v z).other ≤
    A * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 + ((v z).x (lowWords κ N) (lowPower d t) ρ) * ((v z).y (lowWords κ N) (lowPower d t) ρ)) + ((v z).x (lowWords κ N) (lowPower d t) ρ) * u z + rest z
  iu : Integrable (fun z => u z ^ 2) m
  ir : Integrable rest m
  source : (∫ z, u z ^ 2 ∂m) ≤ G * ((∫ z, ((v z).x (lowWords κ N) (lowPower d t) ρ)^2 ∂m) +
    (∫ z, ((v z).y (lowWords κ N) (lowPower d t) ρ)^2 ∂m) + U₁)
  total : (∫ z, rest z ∂m) ≤ W₁

theorem add_low_terms {s x y a A D w o e u r : ℝ}
    (h₁ : e ≤ D * s + a * (x^2 + x*y) + w + o)
    (h₂ : o ≤ (A-a) * (x^2 + x*y) + x*u + r) :
    e ≤ D * s + A * (x^2 + x*y) + x*u + (w + r) := by
  linarith only [h₁,h₂]

def OtherSources.budget {W₂ : ℝ}
    (h : OtherSources m d N t ρ (A₀ - a) G₀ U₁ W₂ v)
    (hc : ∀ z, (v z).p.lam ≤ -c₀)
    (he : ∀ z, (v z).errors (lowWords κ N) (lowPower d t) ρ ν ≤
      D₀ * ν * δ * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 + ((v z).y (lowWords κ N) (lowPower d t) ρ)^2) + a * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 + ((v z).x (lowWords κ N) (lowPower d t) ρ) * ((v z).y (lowWords κ N) (lowPower d t) ρ)) +
      W * lowMass d N t ρ (v z) + Orders.weighted (lowWords κ N) (lowPower d t) ρ (v z).other)
    (ix : Integrable (fun z => ((v z).x (lowWords κ N) (lowPower d t) ρ)^2) m)
    (iy : Integrable (fun z => ((v z).y (lowWords κ N) (lowPower d t) ρ)^2) m)
    (im : Integrable (fun z => lowMass d N t ρ (v z)) m)
    (hm : W * (∫ z, lowMass d N t ρ (v z) ∂m) + W₂ ≤ W₁) :
    LowBudget m d N t ρ ν c₀ A₀ G₀ δ D₀ U₁ W₁ v where
  u := h.u
  rest z := W * lowMass d N t ρ (v z) + h.rest z
  compression := hc
  point z := add_low_terms (he z) (h.point z)
  ix := ix
  iy := iy
  iu := h.iu
  ir := (im.const_mul W).add h.ir
  source := h.source
  total := by
    rw [integral_add (im.const_mul W) h.ir, integral_const_mul]
    exact add_le_add le_rfl h.total |>.trans hm

/-- The full volume loss can be paid even at exponent 1/2.
Here it is placed in the existing allowance at exponent 9/10. -/
theorem volume_allowance {I K F ε M H j₀ B : ℝ} (ι : Type*) [Fintype ι]
    (hm : 0 ≤ M) (hh : 1 ≤ H) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hj : 0 < j₀)
    (hr : 0 < ρ) (hi : ρ ≤ 1) (hK : 0 ≤ K) (hI : I ≤ K * F^2) :
    volumeCost ι M H ν δ j₀ ρ * I +
      (B - volumeCost ι M H ν δ j₀ 1 * K) * (ρ ^ (-(9:ℝ)/10) * F^2 + ε^2) ≤
      B * (ρ ^ (-(9:ℝ)/10) * F^2 + ε^2) := by
  have hn := volumeCost_nonneg ι hm hh hν hδ hj hr
  have hp := volumeCost_nonneg ι hm hh hν hδ hj zero_lt_one
  have hv := (mul_le_mul_of_nonneg_left hI hn).trans (mul_le_mul_of_nonneg_right
    (volumeCost_le ι hm hh hν hδ hj hr hi) (mul_nonneg hK (sq_nonneg _)))
  linarith only [hv,mul_nonneg (mul_nonneg hp hK) (sq_nonneg ε)]

end
end Cusp.StripNorm
