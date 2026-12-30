import MHDFourCusp.PressureCoreBadTerms
import MHDFourCusp.PressureComposition

/-!
The derivative costs are taken on the fixed physical compact set.
Use the physical membership from LowerMatrix.Normalized, not the
normalised jet in the partition. The amplitude is absent from this map.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Set
open PressureRows (Eigen)
open scoped ContDiff BigOperators

theorem speedByResidual_smooth {e : Eigen} {z : Q}
    (h : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (speedByResidual e) z := by
  let c := (symbols e).coeff
  have ha : ContDiffAt ℝ ∞
      (fun y => (c y).M.comp (ContinuousLinearMap.fst ℝ State PressureRows.Bundle)) z :=
    h.smooth.M.clm_comp contDiffAt_const
  have hd : ContDiffAt ℝ ∞
      (fun y => ∑ i : Fin 2, ((c y).D i).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ State PressureRows.Bundle))) z :=
    ContDiffAt.sum fun i _ => (h.smooth.D i).clm_comp contDiffAt_const
  exact h.smooth.J.neg.smul (h.smooth.ℓ.clm_comp (ha.add hd))

theorem speedByResidual_finite_cost {e : Eigen} {K : Set Q}
    (hk : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) (N : ℕ) :
    ∃ D, Products.Derivatives K N D (speedByResidual e) :=
  Products.finite_cost hk (fun z hz => speedByResidual_smooth (hr z hz)) N

/-- Norm of one term after both Leibniz splits and the coefficient partition.
The two residual vectors stay separate, also when one word is empty. -/
theorem speedByResidual_term_norm {e : Eigen} {K : Set Q} {N : ℕ} {D : ℝ}
    {z : Q} {n : ℕ} (hd : Products.Derivatives K N D (speedByResidual e))
    (hz : z ∈ K) (hn : n ≤ N) (w : Fin n → Q) (u : H) (v : State) :
    ‖((iteratedFDeriv ℝ n (speedByResidual e) z w) u) • v‖ ≤
      D * (∏ i, ‖w i‖) * ‖u‖ * ‖v‖ := by
  let A := iteratedFDeriv ℝ n (speedByResidual e) z
  have hA : ‖A‖ ≤ D := hd.bound z hz n hn
  have hW : ‖A w‖ ≤ D * ∏ i, ‖w i‖ :=
    (ContinuousMultilinearMap.le_opNorm A w).trans
      (mul_le_mul_of_nonneg_right hA (Finset.prod_nonneg fun i _ => norm_nonneg (w i)))
  have hU : ‖A w u‖ ≤ D * (∏ i, ‖w i‖) * ‖u‖ :=
    ((A w).le_opNorm u).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg u))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hU (norm_nonneg v)

end MHDFourCusp.MHD.PressureWord.CoreProjection
