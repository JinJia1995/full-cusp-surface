import LowSources

/-!
# Adding a signed volume term to the lower order source estimate

The estimates on the state variables provide an integrable remainder.
A separate volume term can be added after summation over derivative
words. Its integral needs only an upper bound.
-/
namespace Cusp.StripNorm
open MeasureTheory LowTest
noncomputable section

variable {κ Ω T E : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Coercive.Family T E}
  {m : Measure Ω} {t : κ} {d N : ℕ} {ρ A G U₁ W₁ W₂ : ℝ}
  {v : Ω → Columns f (List κ)} {g F : Ω → List κ → ℝ}

structure StateSources (m : Measure Ω) (d N : ℕ) (t : κ)
    (ρ A G U₁ W₁ : ℝ) (v : Ω → Columns f (List κ)) (g : Ω → List κ → ℝ) where
  u : Ω → ℝ
  rest : Ω → ℝ
  point : ∀ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (g z) ≤
    A * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 +
      (v z).x (lowWords κ N) (lowPower d t) ρ * (v z).y (lowWords κ N) (lowPower d t) ρ) +
      (v z).x (lowWords κ N) (lowPower d t) ρ * u z + rest z
  iu : Integrable (fun z => u z ^ 2) m
  ir : Integrable rest m
  source : (∫ z, u z ^ 2 ∂m) ≤ G * ((∫ z, ((v z).x (lowWords κ N) (lowPower d t) ρ)^2 ∂m) +
    (∫ z, ((v z).y (lowWords κ N) (lowPower d t) ρ)^2 ∂m) + U₁)
  total : (∫ z, rest z ∂m) ≤ W₁

def StateSources.add_volume (h : StateSources m d N t ρ A G U₁ (W₁ - W₂) v g)
    (he : ∀ z α, (v z).other α = g z α + F z α)
    (hi : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)) m)
    (hb : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) ∂m) ≤ W₂) :
    OtherSources m d N t ρ A G U₁ W₁ v where
  u := h.u
  rest z := h.rest z + Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)
  point z := by
    have hs : Orders.weighted (lowWords κ N) (lowPower d t) ρ (v z).other =
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (g z) +
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) := by
      simp only [Orders.weighted, he z, mul_add, Finset.sum_add_distrib]
    rw [hs, ← add_assoc]
    exact add_le_add (h.point z) le_rfl
  iu := h.iu
  ir := h.ir.add hi
  source := h.source
  total := by
    rw [integral_add h.ir hi]
    exact (add_le_add h.total hb).trans_eq (sub_add_cancel _ _)

end
end Cusp.StripNorm
