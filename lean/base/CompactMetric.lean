import LocalEnergy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Uniform bounds for the symmetrizer

We first restrict the quadratic form to the product of the state set
and the unit sphere. The bounds there extend to all vectors by homogeneity.
The compactness estimates also apply when the product is empty.
-/

namespace Cusp.Reg
open Set

theorem compact_metric {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} {B : E → LocalEnergy.Form E}
    (hW : IsCompact W) (hB : ∀ w ∈ W, ContDiffAt ℝ 1 B w)
    (pos : ∀ w ∈ W, ∀ z, z ≠ 0 → 0 < B w z z) :
    ∃ l u : ℝ, 0 < l ∧ 0 ≤ u ∧ ∀ w ∈ W, ∀ z,
      l * ‖z‖^2 ≤ B w z z ∧ B w z z ≤ u * ‖z‖^2 := by
  let K := W ×ˢ Metric.sphere (0 : E) 1
  let Q := fun p : E × E => B p.1 p.2 p.2
  have compact : IsCompact K := hW.prod (isCompact_sphere (0 : E) 1)
  have hb : ContinuousOn (fun p : E × E => B p.1) K :=
    fun p hp => ((hB p.1 hp.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have cont : ContinuousOn Q K :=
    (hb.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have positive : ∀ p ∈ K, 0 < Q p := by
    intro p hp
    apply pos p.1 hp.1
    intro hz
    have unit : ‖p.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    rw [hz, norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨l,hl,lower⟩ := compact.exists_forall_le' cont positive
  obtain ⟨u,upper⟩ := compact.exists_bound_of_continuousOn cont
  refine ⟨l,max u 0,hl,le_max_right _ _,?_⟩
  intro w hw z
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let v := ‖z‖⁻¹ • z
  have mem : (w,v) ∈ K := by
    refine ⟨hw,?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    rw [show v = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have high : Q (w,v) ≤ max u 0 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (upper _ mem).trans (le_max_left _ _)
  have rescale : B w z z = Q (w,v) * ‖z‖^2 := by
    have eq : ‖z‖ • v = z := smul_inv_smul₀ hn.ne' z
    calc
      _ = B w (‖z‖ • v) (‖z‖ • v) := by rw [eq]
      _ = Q (w,v) * ‖z‖^2 := by
        rw [map_smul (B w) ‖z‖ v, ContinuousLinearMap.smul_apply, map_smul (B w v) ‖z‖ v,
          smul_eq_mul, smul_eq_mul]
        change ‖z‖ * (‖z‖ * B w v v) = B w v v * ‖z‖^2
        ring
  rw [rescale]
  exact ⟨mul_le_mul_of_nonneg_right (lower _ mem) (sq_nonneg _),
    mul_le_mul_of_nonneg_right high (sq_nonneg _)⟩

end Cusp.Reg
