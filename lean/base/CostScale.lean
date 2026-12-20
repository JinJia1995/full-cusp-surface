import CostRealization

/-!
# Keeping the linear dependence on the size of the data

Multiplying both the entrance size and the desired energy bound by
the same factor preserves the comparison inequality. All coefficients
in the two energy balances remain fixed.
-/
namespace Cusp.StripNorm

variable {d N : ℕ} {c R ε K ξ : ℝ}

noncomputable section

def Costs.scale (k : Costs d N c R ε K) (ξ : ℝ) : Costs d N c (ξ*R) (ξ*ε) K where
  L := k.L
  c₀ := k.c₀
  cM := k.cM
  D₀ := k.D₀
  M := k.M
  radius := k.radius
  A₀ := k.A₀
  G := k.G
  ζ := k.ζ
  ν := k.ν
  δ := k.δ
  A := k.A
  B := k.B
  param := k.param
  hc₀ := k.hc₀
  hL := k.hL
  hA := k.hA
  hB := k.hB
  hG := k.hG
  hN := k.hN
  small := by
    rw [mul_pow ξ, mul_pow ξ]
    apply le_trans _ (mul_le_mul_of_nonneg_left k.small (sq_nonneg ξ))
    exact le_of_eq (by ring)

theorem scale_sizes {ε₀ j P ρ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1)
    (hr : 0 ≤ R) (hu : R ≤ 1/2) (he : ε^2 < 1)
    (hs : (1+1/j) * ε₀^2 ≤ ε^2) (hp : P * ε₀ + 2 * (P * R) / c ≤ ρ / 2) :
    ξ*R ≤ 1/2 ∧ (ξ*ε)^2 < 1 ∧ (1+1/j)*(ξ*ε₀)^2 ≤ (ξ*ε)^2 ∧
      P * (ξ*ε₀) + 2 * (P * (ξ*R)) / c ≤ ξ * (ρ/2) := by
  refine ⟨(mul_le_of_le_one_left hr hξ₁).trans hu,?_,?_,?_⟩
  · rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hξ hξ₁)).trans_lt he
  · rw [mul_pow, mul_pow ξ ε, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg ξ)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hp hξ)
    exact le_of_eq (by ring)

end
end Cusp.StripNorm
