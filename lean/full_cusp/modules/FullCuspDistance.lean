import FullCuspBoundary

namespace Cusp.FullBoundary

open Set Filter Cartesian FullAtlas MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Problem n E}

/-- Distance to the same-time section of the causal past, extended continuously
to the entire spacetime lift. The differential estimate is one-sided and
applies to all velocities in the propagation set. -/
structure Distance (d : Development P) (p : Space n) where
  D : Space n → ℝ
  L : ℝ
  pos : 0 < L
  r : ℝ
  radius : 0 < r
  nonneg : ∀ x, 0 ≤ D x
  cont : Continuous D
  zero : ∀ q ∈ past P.B d.sol p, D q = 0
  closest : ∀ x, time n x ∈ Icc 0 (time n p) →
    ∃ q ∈ past P.B d.sol p, time n q = time n x ∧ dist x q = D x
  lip : ∀ x, time n x ∈ Icc 0 (time n p) → ∀ y, time n y ∈ Icc 0 (time n p) →
    dist (D x) (D y) ≤ L * dist x y
  step : ∀ x, time n x ∈ Ioc 0 (time n p) → D x < r → ∀ w ∈ P.B (d.sol x),
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), D (x - ε • w) ≤ D x + ε * (L * D x + η)
  unit : ∀ x, time n x ∈ Icc 0 (time n p) → D x < r →
    ∀ w ∈ P.B (d.sol x), time n w = 1
  transfer : ∀ x, time n x ∈ Icc 0 (time n p) → D x < r →
    ∀ y, time n y ∈ Icc 0 (time n p) → D y < r →
    ∀ w ∈ P.B (d.sol x), ∃ v ∈ P.B (d.sol y), dist w v ≤ L * dist x y

end
end Cusp.FullBoundary

