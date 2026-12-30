import MHDFourCusp.FieldDriftJets

/-!
# A common bound for the pressure strength and the entire displacement function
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
theorem displacement_continuous {β : I → ℝ} (hb : ∀ s, β s ∈ fields)
    (hc : Continuous β) :
    Continuous (fun s => displacement (V s) (q s) (β s)) := by
  have ht : Continuous (fun s => factor (β s)) := by unfold factor; fun_prop
  have hv := (shift_continuous hb hc h hj hs .rightFast).sub
    (shift_continuous hb hc h hj hs .rightSlow)
  exact hv.neg.div
    (ht.div ((strength_continuous h hj hs).mul (denominator_continuous.comp hc))
      (fun s => (mul_pos (h s).amplitude (denominator_pos (hb s))).ne'))
    (fun s => (coefficient_pos (hb s) (h s).amplitude).ne')

theorem common_bound :
    ∃ M > (0:ℝ), ∀ s, strength (V s) (q s) ≤ M ∧
      ∀ b ∈ fields, |displacement (V s) (q s) b| ≤ M := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  have g := displacement_continuous (I := I × ↥fields)
    (V := fun s => V s.1) (q := fun s => q s.1) (β := fun s => s.2)
    (fun s => h s.1) (fun n => (hj n).comp continuous_fst) (fun s => hs s.1)
    (fun s => s.2.property) (continuous_subtype_val.comp continuous_snd)
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuousOn
  obtain ⟨A,ha⟩ := isCompact_univ.exists_bound_of_continuousOn
    (strength_continuous h hj hs).continuousOn
  refine ⟨max 1 (max A M),zero_lt_one.trans_le (le_max_left _ _),fun s => ⟨?_,?_⟩⟩
  · have t := ha s (mem_univ _)
    rw [Real.norm_eq_abs] at t
    exact ((le_abs_self _).trans t).trans ((le_max_left A M).trans (le_max_right _ _))
  · intro b hb
    have t := hm (s,⟨b,hb⟩) (mem_univ _)
    rw [Real.norm_eq_abs] at t
    exact t.trans ((le_max_right A M).trans (le_max_right _ _))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.displacement_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.common_bound
