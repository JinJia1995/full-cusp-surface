import MHDFourCusp.HighStartFace

/-!
# The last possible continuation test

All times strictly below the supremum of the reached times admit
longer physical prefixes. At the supremum there is an obstruction
precisely when the spacing stays uniformly positive. Once the
slice estimate has identified physical and controlled prefixes, the
criterion can be written using the spacing at reached times alone.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary
open MHD Set Filter Topology
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε Y : ℝ} {i : Family} {B : Box} {g : PressureRows.Chart}
  {P : FullBoundary.Problem 2 State}

/-- The test at a time t below the supremum is automatic, whether
or not the minimum stays bounded away from zero up to t. -/
theorem progress_before_sup (hn : (physicalPrefixes P B g).Nonempty) {t : ℝ}
    (ht : t < sSup (physicalPrefixes P B g)) :
    ∃ s ∈ physicalPrefixes P B g, t < s :=
  exists_lt_of_lt_csSup hn ht

/-- The equality of prefix sets is provided by `full_prefixes`.
In particular a positive limiting spacing is exactly the remaining
obstruction to the continuation test. -/
theorem progress_iff_small
    (he : 0 < ε) (h₀ : μ B g B.start ≤ (51/50)*i.k*ε^51)
    (hh : physicalPrefixes P B g = regularPrefixes P B g i ε Y) :
    Progress P B g ε ↔ ∀ j > (0:ℝ), ∃ t ∈ physicalPrefixes P B g, μ B g t < j := by
  classical
  let S := physicalPrefixes P B g
  have reg {s} (h : s ∈ S) : s ∈ regularPrefixes P B g i ε Y := hh ▸ h
  have bounds (s) (hs : s ∈ S) := regular_duration he h₀ (reg hs)
  constructor
  · intro hp j hj
    have ha : B.start ≤ B.start + (51/49)*ε^50 :=
      le_add_of_nonneg_right (by positivity)
    obtain ⟨v,hv,hv'⟩ := hp B.start (left_mem_Icc.mpr ha) 1 zero_lt_one (by simp)
    have hn : S.Nonempty := ⟨v,hv⟩
    have hb : BddAbove S := ⟨_,fun s hs => (bounds s hs).2⟩
    have ht : sSup S ∈ Icc B.start (B.start + (51/49)*ε^50) :=
      ⟨hv'.le.trans (le_csSup hb hv),csSup_le hn (fun s hs => (bounds s hs).2)⟩
    by_contra! hf
    have before (s) (hs : s ∈ Ico B.start (sSup S)) : s ∈ S ∧ j ≤ μ B g s := by
      obtain ⟨v,hv,hv'⟩ := progress_before_sup hn hs.2
      have hw := physical_previous hv (show s ∈ Icc B.start v from ⟨hs.1,hv'.le⟩)
      exact ⟨hw,hf s hw⟩
    obtain ⟨v,hv,hv'⟩ := hp _ ht j hj before
    exact not_lt_of_ge (le_csSup hb hv) hv'
  intro hs t _ j hj h
  apply Classical.byContradiction
  intro hn
  push_neg at hn
  by_cases ht : t ∈ S
  · obtain ⟨hp,hf⟩ := regular_clock (reg ht)
    obtain ⟨s,h₁,h₂⟩ := hs _ hp
    have hu := hf s ⟨(bounds s h₁).1,hn s h₁⟩
    have hv := mul_nonneg (mul_pos (fraction_pos i) he).le (sub_nonneg.mpr (hn s h₁))
    exact not_lt_of_ge ((le_add_of_nonneg_right hv).trans hu) h₂
  obtain ⟨s,h₁,h₂⟩ := hs j hj
  have hst : s < t := lt_of_le_of_ne (hn s h₁) (fun heq => ht (heq ▸ h₁))
  exact not_lt_of_ge (h s ⟨(bounds s h₁).1,hst⟩).2 h₂

/-- Nonemptiness follows from `Cell.prefix_of_face` on a positive
incoming interval. It matters here because the real infimum of
the empty set is defined to be zero. -/
theorem progress_iff_infimum
    (he : 0 < ε) (h₀ : μ B g B.start ≤ (51/50)*i.k*ε^51)
    (hh : physicalPrefixes P B g = regularPrefixes P B g i ε Y)
    (hn : (physicalPrefixes P B g).Nonempty) :
    Progress P B g ε ↔ sInf (μ B g '' physicalPrefixes P B g) = 0 := by
  rw [progress_iff_small he h₀ hh]
  have hl : 0 ∈ lowerBounds (μ B g '' physicalPrefixes P B g) := by
    rintro v ⟨s,hs,rfl⟩
    rw [hh] at hs
    exact (regular_clock hs).1.le
  constructor
  · intro h
    refine le_antisymm ?_ (le_csInf (hn.image _) hl)
    apply le_of_not_gt
    intro hp
    obtain ⟨s,hs,hv⟩ := h _ hp
    exact not_lt_of_ge (csInf_le ⟨0,hl⟩ (mem_image_of_mem _ hs)) hv
  intro h j hj
  obtain ⟨v,⟨s,hs,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (hn.image (μ B g)) (h.trans_lt hj)
  exact ⟨s,hs,hv⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
