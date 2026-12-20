import UniformTest
import MetricLift

/-!
# A single coercive family on the coefficient region

The metric comparison gives strict positivity at every point of the
region. Together with self-adjointness for this metric, it lets us use
the same compact parameter set for both coordinate lines.
-/

namespace Cusp.StripNorm
open Frame Set

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}

theorem UniformTest.region_family (h : UniformTest b S K M H)
    (p : NormalRows.Region b K W) (hS : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hs : ∀ z ∈ K, ∀ v w, S z ((b.coeff z).M v) w = S z v ((b.coeff z).M w)) :
    ∃ f : Coercive.Family K E, ∀ z ∈ interior K, MetricLift b S f z := by
  have hc : ContinuousOn S K := fun z hz => (hS z hz).continuousAt.continuousWithinAt
  have hp (z) (hz : z ∈ K) (v : E) (hv : v ≠ 0) : 0 < S z v v := by
    have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    apply lt_of_mul_lt_mul_left _ (zero_le_one.trans h.metric)
    rw [mul_zero]
    exact hpos.trans_le (h.form z hz v).reverse
  exact ⟨MetricLift.restriction p hc hp h.symm hs,
    fun _ hz => MetricLift.of_region p hc hp h.symm hs hz⟩

end Cusp.StripNorm
