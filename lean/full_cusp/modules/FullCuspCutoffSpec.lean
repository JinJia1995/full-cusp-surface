import FullCuspBoundary

/-! A smooth test localizing the comparison current to the past. -/
namespace Cusp.FullBoundary
open Filter Set Cartesian
open scoped Topology ContDiff
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Problem n E}

structure Cutoff (d : Development P) (p : Space n) (D : Space n → ℝ) (r : ℝ) where
  χ : Space n → ℝ
  smooth : ContDiff ℝ 1 χ
  nonneg : ∀ q, 0 ≤ χ q
  covers : ∀ q ∈ past P.B d.sol p, 0 < χ q
  outside : ∀ q, time n q ∈ Icc 0 (time n p) → r ≤ D q → χ =ᶠ[𝓝 q] 0
  oriented : ∀ q, time n q ∈ Ioc 0 (time n p) → D q < r →
    ∀ w ∈ P.B (d.sol q), fderiv ℝ χ q w ≤ 0

end Cusp.FullBoundary
