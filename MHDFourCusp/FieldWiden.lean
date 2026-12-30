import MHDFourCusp.FieldCommon
import MHDFourCusp.FieldTransition

/-!
# One quadratic interval coefficient for a compact family
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem Pair.widen {V : ℝ → ℝ} {q b ε K C C' u v : ℝ}
    (p : Pair V q b ε K C u v) (le : C ≤ C') :
    Pair V q b ε K C' u v :=
  ⟨p.gap,fun h => p.fast (lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (sq_nonneg _)) h),
    fun h => p.slow (lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (sq_nonneg _)) h)⟩

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {V : I → ℝ → ℝ} {q : I → ℝ}
    {D : ℝ}
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0)
include h hj hs

theorem common_transition {K : ℝ} (hk : 0 < K) :
    ∃ C > (0:ℝ), ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e, ∀ s b, b ∈ fields →
    ∀ (T : Cauchy.SurfaceData) t, (∀ i, Cauchy.TorusPeriodic (T i)) →
      (∀ i, Continuous (T i)) → BranchGaps b (q s) ε K (V s) T →
      (∀ i y, t ≤ T i y) → Transition (V s) (q s) b ε K C T t := by
  obtain ⟨M,hM,all⟩ := common_bound h hj hs
  obtain ⟨L,hL,bound⟩ := common_slope h hj hs
  have hC : 0 < 4*(16*M*K+L*M) := by positivity
  refine ⟨_,hC,1/4/L,by positivity,?_⟩
  intro ε he s b hb T t per reg g low
  refine transition (h s).amplitude he.1 hC per reg ?_ low
  intro i j hi hj w z
  apply ((h s).pair hb he.1 hk hL ((lt_div_iff₀ hL).mp he.2).le
    (bound s b hb) hi hj (g i j hi hj w z)).widen
  have m := (all s).1
  have n : |ν (V s) (q s)| ≤ M := (all s).2 b₀ critical_mem
  linarith only [mul_le_mul_of_nonneg_right m hk.le,mul_le_mul_of_nonneg_left n hL.le]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Pair.widen
#print axioms MHDFourCusp.MHD.General.SingleBump.common_transition
