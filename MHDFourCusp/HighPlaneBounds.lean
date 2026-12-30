import MHDFourCusp.HighPlane

/-!
# One reference constant for the entire entrance cell

The state estimate has order n. The first derivative of the position
is estimated at the same order, so the position words can have length
n+1. We take the maximum over the finite set of all these words.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open Regional (planeProj)

variable {i : Family} {ρ L B : ℝ}

structure PlaneBound (c : Sample i ρ L B) (n : ℕ) (C : ℝ) : Prop where
  packed : ∀ α : Word, α.length ≤ n →
    ‖jet α (planeState c.w ∘ planeProj) c.p‖ ≤ C
  position : ∀ α : Word, α.length ≤ n+1 → 0 < α.length →
    ‖jet α (c.w.Φ ∘ planeProj) c.p‖ ≤ C

theorem plane_bounds (i : Family) (ρ L B : ℝ) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ W ∈ 𝓝[>] (0:ℝ), ∀ c : Sample i ρ L B, c.ε ∈ W → PlaneBound c n C := by
  let I := StripNorm.words Index n
  let J := (StripNorm.words Index (n+1)).erase []
  let u (c : Sample i ρ L B) (α : I) := jet α.val (planeState c.w ∘ planeProj) c.p
  let v (c : Sample i ρ L B) (α : J) := jet α.val (c.w.Φ ∘ planeProj) c.p
  have hu : Uniform (Sample.incoming i ρ L B) u := Uniform.pi (fun α => plane_state α.val)
  have hv : Uniform (Sample.incoming i ρ L B) v := Uniform.pi
    (fun α => plane_position α.val (Finset.mem_erase.mp α.property).1)
  obtain ⟨C,_,hC⟩ := hu.prod hv
  obtain ⟨W,hW,hw⟩ := hC
  refine ⟨max 1 C,le_max_left _ _,W,hW,?_⟩
  intro c hc
  have hb : ‖(u c,v c)‖ ≤ max 1 C := (hw hc).trans (le_max_right _ _)
  rw [Prod.norm_def,max_le_iff] at hb
  constructor
  · intro α ha
    have hm : α ∈ I := StripNorm.mem_words.mpr ha
    exact (norm_le_pi_norm (u c) ⟨α,hm⟩).trans hb.1
  · intro α ha hp
    have hm : α ∈ J := Finset.mem_erase.mpr
      ⟨List.ne_nil_of_length_pos hp,StripNorm.mem_words.mpr ha⟩
    exact (norm_le_pi_norm (v c) ⟨α,hm⟩).trans hb.2

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
