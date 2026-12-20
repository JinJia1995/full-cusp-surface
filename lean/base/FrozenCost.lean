import FrozenSmooth
import LocalOperator

/-!
# Estimating L on a closed range of first derivatives

The domain of the maximum is K times a closed ball of first derivatives.
The commuted word enters only through the vector on which L acts.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E} {t a : κ} {y : ι → κ}

variable [Fintype κ] {K : Set (Q ι E)} {B P : ℝ}

/-- A bound on the same operator at every admissible first derivative. -/
def Bounded (b : Symbols ι E) (t a : κ) (y : ι → κ) (K : Set (Q ι E)) (B P : ℝ) :=
  ∀ w : Site κ ι E, w.1 ∈ K → (∀ i, ‖w.2 i‖ ≤ B) → ‖linear b t a y w‖ ≤ P

theorem bounded_exists [FiniteDimensional ℝ E] (hk : IsCompact K)
    (hb : ∀ z ∈ K, b.RegularAt z) (t a : κ) (y : ι → κ) (hB : 0 ≤ B) :
    ∃ P : ℝ, Bounded b t a y K B P := by
  let T := K ×ˢ Metric.closedBall (0 : κ → Q ι E) B
  have ht : IsCompact T := hk.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun w => ‖linear b t a y w‖) T := by
    intro w hw
    have hd := ((residual_smooth (w := w) (hb _ hw.1) t a y).fderiv_right
      (m := 0) (by simp))
    exact (hd.clm_comp (contDiffAt_const (c := injectState κ ι E))).continuousAt.norm.continuousWithinAt
  obtain ⟨P,hP⟩ := ht.bddAbove_image hc
  refine ⟨P,fun w hw hv => hP ⟨w,⟨hw,?_⟩,rfl⟩⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_iff_of_nonneg hB).mpr hv

theorem pieces_bound {w : Site κ ι E} (h : ‖linear b t a y w‖ ≤ P)
    (c : Coeff ι E) (u : Data ι E) :
    let L := pieces b t a y w u
    ‖L.v‖ ≤ P * LocalOperator.size c u ∧
    (∀ i, ‖L.compat i‖ ≤ P * LocalOperator.size c u) ∧
    (∀ i, |L.k i| ≤ P * LocalOperator.size c u) := by
  let g := linear b t a y w (u.v,u.w)
  have hs : ‖(u.v,u.w)‖ ≤ LocalOperator.size c u := by
    simp only [LocalOperator.size, Prod.norm_def]
    exact max_le_max le_rfl (le_max_left _ _)
  have hg : ‖g‖ ≤ P * LocalOperator.size c u :=
    ((linear b t a y w).le_opNorm _).trans
      (mul_le_mul h hs (norm_nonneg _) ((norm_nonneg _).trans h))
  refine ⟨(norm_fst_le g).trans hg,fun i => (norm_le_pi_norm g.2.1 i).trans
    ((norm_fst_le g.2).trans ((norm_snd_le g).trans hg)),fun i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm g.2.2 i).trans ((norm_snd_le g.2).trans ((norm_snd_le g).trans hg))

end
end Cusp.StripNorm.Frozen
