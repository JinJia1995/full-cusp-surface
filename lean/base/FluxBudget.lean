import HighUniform
import MomentIntegral

/-!
# Summing the highest order source pairings

Only the integrable source bound is summed over derivative words.
The fluxes retain their signs and their original weights. This permits
cancellation on the strip before estimating the remaining integral.
-/

namespace Cusp.StripNorm
open MeasureTheory Weights
noncomputable section

def sumCost (ι κ : Type*) [Fintype κ] [DecidableEq κ] (N : ℕ) (t : κ)
    (P M H Bf Br Y : ℝ) :=
  ∑ α ∈ topWords κ N, TopTest.pairCost ι P M H (α.count t) (testedCost M H) Bf Br Y

variable {P M H Bf Br Y : ℝ}

theorem sumCost_nonneg (ι κ : Type*) [Fintype κ] [DecidableEq κ] (N : ℕ) (t : κ)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ testedCost M H)
    (hf : 0 ≤ Bf) (hr : 0 ≤ Br) (hY : 0 ≤ Y) :
    0 ≤ sumCost ι κ N t P M H Bf Br Y :=
  Finset.sum_nonneg fun α _ =>
    TopTest.pairCost_nonneg ι (α.count t) hP hM hH hK hf hr hY

variable {ι κ Ω E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {t : κ} {μ ε F A a : ℝ} {u : List κ → Ω → TopTest.Jet ι E}

structure FluxBudget (m : Measure Ω) (d N : ℕ) (t : κ) (μ err : ℝ)
    (u : List κ → Ω → TopTest.Jet ι E) : Prop where
  integrable : ∀ α ∈ topWords κ N, Integrable (fun z => (u α z).rest) m
  flux_integrable : ∀ α ∈ topWords κ N, Integrable (fun z => (u α z).fluxRest) m
  total : Orders.weighted (topWords κ N) (topPower d N t) μ
    (fun α => ∫ z, (u α z).fluxRest ∂m) ≤ err

omit [Fintype κ] in
theorem top_power_weight (d : ℕ) (t : κ) (hm : 0 < μ) {α : List κ} (ha : α.length = N) :
    μ ^ (2 * topPower d N t α) = Exchange.weight μ (s₀ d) t α ^ 2 := by
  unfold topPower timeCount Bootstrap.exponent Exchange.weight ρ
  rw [ha, two_mul, Real.rpow_add hm, pow_two]

/-- The source estimates require only the part of the final budget
proportional to F². The extra allowance for the collar is nonnegative. -/
theorem FluxBudget.top_rest
    (h : FluxBudget m d N t μ
      ((A - sumCost ι κ N t P M H Bf Br Y) * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2)) u)
    (hm : 0 < μ) (h1 : μ ≤ 1) (hP : 0 ≤ P) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hK : 0 ≤ testedCost M H) (hf : 0 ≤ Bf) (hr : 0 ≤ Br) (hY : 0 ≤ Y)
    (mom : ∀ α : List κ, α.length = N →
      TopTest.Moments m μ (Exchange.weight μ (s₀ d) t α ^ 2) F
        (testedCost M H) Bf Br Y (α.count t) (u α))
    (hp : ∀ α : List κ, α.length = N → ∀ z, (u α z).p = α.count t)
    (hg : ∀ α : List κ, α.length = N → ∀ z, Equivalence.Bounds (u α z).c a M)
    (hs : ∀ α : List κ, α.length = N → ∀ z v, Equivalence.Compare H ((u α z).A v v) (‖v‖^2))
    (hl : ∀ α : List κ, α.length = N → ∀ z, μ ≤ (u α z).c.J)
    (hi : ∀ α : List κ, α.length = N → ∀ z, (u α z).c.J ≤ 1)
    (hd : ∀ α : List κ, α.length = N → ∀ z, |(u α z).dJ .t| ≤ P)
    (hχ : ∀ α : List κ, α.length = N → ∀ z, (u α z).χ^2 ≤ 1) :
    TopRest m d N t μ (A * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2)) u := by
  refine ⟨h.integrable, ?_⟩
  have hc := sumCost_nonneg ι κ N t hP hM hH hK hf hr hY
  calc
    _ ≤ sumCost ι κ N t P M H Bf Br Y * (μ ^ (-(4:ℝ)/5) * F^2) +
        Orders.weighted (topWords κ N) (topPower d N t) μ
          (fun α => ∫ z, (u α z).fluxRest ∂m) := by
      unfold Orders.weighted sumCost
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α ha => ?_
      have hn := mem_topWords.mp ha
      rw [top_power_weight d t hm hn]
      exact (mom α hn).rest_le hm h1 (sq_nonneg _) hP hM hH hK hY
        (hp α hn) (hg α hn) (hs α hn) (hl α hn) (hi α hn) (hd α hn) (hχ α hn)
        (h.integrable α ha) (h.flux_integrable α ha)
    _ ≤ sumCost ι κ N t P M H Bf Br Y * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2) +
        (A - sumCost ι κ N t P M H Bf Br Y) * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) hc) h.total
    _ = _ := by ring

end
end Cusp.StripNorm
