import MHDFourCusp.FieldCompact
import MHDFourCusp.FieldRegimes

/-!
# A positive time margin uniform on compact families passing the variation test
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {V : I → ℝ → ℝ} {q : I → ℝ}
    {D : ℝ}
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0)
include h hj hs

omit [CompactSpace I] in
theorem height_continuous : Continuous fun s => V s (q s) := by
  have hl : Continuous q := by
    have e := label_continuous (b := fun _ : I => b₀) (fun _ => critical_mem)
      continuous_const hs (fun s => (h s).initial critical_mem) hj .rightFast
    simpa only [label,show Family.rightFast.sign = 1 by rfl,one_mul] using e
  have hp := (profile_jets (fun s => (h s).plane) hj).joint.comp (continuous_id.prodMk hl)
  exact (coord p).continuous.comp hp

/-- No continuity of a variation functional is needed here. The
compactness argument uses only the height and the leading time. -/
theorem time_margin (hv : ∀ s x, 0 ≤ V s x) :
    ∃ H > (0:ℝ), ∀ s, tail (V s) (q s) ≤ 396/100 * V s (q s) →
      2*H ≤ -sigma (V s) (q s) b₀ := by
  have ht : Continuous fun s => commonTime (V s) (q s) :=
    continuous_const.div ((strength_continuous h hj hs).mul continuous_const)
      (fun s => (mul_pos (h s).amplitude (Hf_pos critical_mem)).ne')
  have g : Continuous fun s => (204/100000:ℝ)*V s (q s)*commonTime (V s) (q s) :=
    (continuous_const.mul (height_continuous h hj hs)).mul ht
  obtain ⟨r,hr,lower⟩ := isCompact_univ.exists_forall_le' g.continuousOn
    (a := (0:ℝ)) (fun s _ => mul_pos (mul_pos (by norm_num) ((h s).height (hv s)))
      (h s).time_positive)
  refine ⟨r/2,half_pos hr,fun s he => ?_⟩
  have e := (div_le_iff₀ (h s).time_positive).mp ((h s).small_variation (hv s) he)
  linarith only [e,lower s (mem_univ _)]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.height_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.time_margin
