import MHDFourCusp.TiltedPrimalSource
import MHDFourCusp.LowerMatrixUnits
import ValueRate

/-! In normalized variables the state component of the value source has an
extra amplitude factor. The position component is unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp FromGraph
open PressureRows (Chart Eigen)
open scoped ContDiff

def primalPairScale (ε : ℝ) : (State × ℝ) →L[ℝ] (State × ℝ) :=
  (ε • ContinuousLinearMap.fst ℝ State ℝ).prod (ContinuousLinearMap.snd ℝ State ℝ)

theorem primal_pair_contraction (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (z : State × ℝ) :
    ‖primalPairScale ε z‖ ≤ ‖z‖ := by
  change ‖(ε • z.1, z.2)‖ ≤ _
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  exact max_le_max (by simpa using mul_le_mul_of_nonneg_right he₁ (norm_nonneg z.1)) le_rfl

theorem primal_normalized_rhs (e : Eigen) (ε : ℝ) (he : ε ≠ 0) (z : Q) :
    ValueRate.rhs (symbols (e.scaled ε)) z =
      primalPairScale ε (ValueRate.rhs (symbols e) (LowerMatrix.normalized ε z)) := by
  let b := symbols e
  let bε := symbols (e.scaled ε)
  let n := LowerMatrix.normalized ε z
  have hflux : Compatible.flux b n = ε⁻¹ • Compatible.flux bε z := by
    change b.M (Normal.Symbols.uk z) (ε⁻¹ • z.2.2.1) +
      (∑ i, b.D i z.1 (ε⁻¹ • z.2.2.2 i)) =
      ε⁻¹ • (b.M (Normal.Symbols.uk z) z.2.2.1 + ∑ i, b.D i z.1 (z.2.2.2 i))
    simp only [map_smul,smul_add,Finset.smul_sum]
  have hσ : (b.coeff n).σ = (bε.coeff z).σ := by
    change -e.ℓ (Compatible.flux b n) = -(ε⁻¹ • e.ℓ) (Compatible.flux bε z)
    rw [hflux,map_smul,ContinuousLinearMap.smul_apply]
  have hlong : FromGraph.longitudinal bε z = ε • FromGraph.longitudinal b n := by
    change ε • b.R (Normal.Symbols.uk z) + z.2.1.1 • z.2.2.1 =
      ε • (b.R (Normal.Symbols.uk z) + z.2.1.1 • (ε⁻¹ • z.2.2.1))
    rw [smul_add,smul_comm ε z.2.1.1,smul_inv_smul₀ he]
  apply Prod.ext
  · change -Compatible.flux bε z - (bε.coeff z).σ • FromGraph.longitudinal bε z =
      ε • (-Compatible.flux b n - (b.coeff n).σ • FromGraph.longitudinal b n)
    rw [hflux,hσ,hlong,smul_sub,smul_neg,smul_inv_smul₀ he,smul_comm ε (bε.coeff z).σ]
  · change b.Λ (Normal.Symbols.uk z) - z.2.1.1 * (bε.coeff z).σ =
      b.Λ (Normal.Symbols.uk z) - z.2.1.1 * (b.coeff n).σ
    rw [hσ]

theorem primal_native_normalized (q : Chart) (F : Point → Point) (e : Eigen)
    (ε : ℝ) (he : ε ≠ 0) (hqe : q.e = e.scaled ε) :
    nativeRhs q ∘ F =
      primalPairScale ε ∘ ValueRate.rhs (symbols e) ∘ LowerMatrix.normalized ε ∘ state q ∘ F := by
  funext y
  change ValueRate.rhs (symbols q.e) (state q (F y)) = _
  rw [hqe]
  exact primal_normalized_rhs e ε he _

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
