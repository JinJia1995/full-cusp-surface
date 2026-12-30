import MHDFourCusp.TiltedRestart27Prefix
import MHDFourCusp.HighRate
import MHDFourCusp.HighDriftProgress

/-!
# Removing the rate and trace tests from the local continuation problem

A regular physical prefix means that the chart satisfies the
undifferentiated strip hypotheses and represents physical solutions
of the prescribed Cauchy problem. No derivative bound is included.
It suffices to estimate the collar and the direct energy on the
last slice of each short, weakly compressed physical prefix. The
set of physical prefixes then coincides with the set for which the
trace estimate is available.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Top (Tube μ)
open MHD.PressureWord.TerminalTrace (through)
open ClockVariation

variable {P₁ : FullBoundary.Problem 2 State} {i : Family} {B : Box} {f g : PressureRows.Chart}
  {δ ε K A M Y t : ℝ} {n : ℕ}

theorem physical_previous (ht : t ∈ physicalPrefixes P₁ B g) :
    Icc B.start t ⊆ physicalPrefixes P₁ B g := by
  obtain ⟨ht,h,hr⟩ := ht
  intro s hs
  exact ⟨hs.1,Restriction.strip h (t := s) hs,fun r h' => hr r ⟨h'.1,h'.2.trans hs.2⟩⟩

theorem regular_is_physical : regularPrefixes P₁ B g i ε Y ⊆ physicalPrefixes P₁ B g := by
  rintro s ⟨h,⟨_,_,_,_,_,_,_,_,_,tube,_⟩,hr⟩
  exact ⟨h,⟨tube.smooth,fun _ _ _ _ => contDiffAt_id,tube.solution,tube.coordinate⟩,hr⟩

def SliceTest (P₁ : FullBoundary.Problem 2 State) (B : Box) (g : PressureRows.Chart)
    (i : Family) (ε A M : ℝ) (n : ℕ) : Prop :=
  ∀ s, ∀ hs : B.start ≤ s, s ∈ physicalPrefixes P₁ B g → s-B.start ≤ 2*ε^50 →
    (∃ r R D, Tube (through B s hs) g id rest r R D (fraction i*ε)) →
    Sobolev.Collar B g n A s ∧ ε^2 * Hierarchy.direct B g n s ≤ M

theorem SliceTest.prefix (h : SliceTest P₁ B g i ε A M n)
    (ht : B.start ≤ t) (hp : t ∈ physicalPrefixes P₁ B g) (hl : t-B.start ≤ 2*ε^50)
    (hT : ∃ r R D, Tube (through B t ht) g id rest r R D (fraction i*ε)) :
    Scaled (through B t ht) g n A M ε := by
  obtain ⟨r,R,D,hT⟩ := hT
  have hh (s) (hs : s ∈ Icc B.start t) :=
    h s hs.1 (physical_previous hp hs) ((sub_le_sub_right hs.2 _).trans hl)
      ⟨r,R,D,Restriction.tube hT (t := s) hs⟩
  exact ⟨fun s hs => (hh s hs).1,fun s hs => (hh s hs).2⟩

/-- This continuation test contains neither a trace cost nor an
amplitude-dependent tolerance for the rate. -/
def Progress (P₁ : FullBoundary.Problem 2 State) (B : Box) (g : PressureRows.Chart) (ε : ℝ) :=
  ∀ t ∈ Icc B.start (B.start + (51/49)*ε^50), ∀ j > (0:ℝ),
    (∀ s ∈ Ico B.start t, s ∈ physicalPrefixes P₁ B g ∧ j ≤ μ B g s) →
    ∃ u ∈ physicalPrefixes P₁ B g, t < u

theorem full_prefixes (i : Family) (δ : ℝ) (hd : 0 < δ) (K A M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {P₁ : FullBoundary.Problem 2 State} {B : Box} {f g : PressureRows.Chart} {n : ℕ},
      ReadyFace i B f δ ε K → MatchesFace B f B g → 16 ≤ n →
      SliceTest P₁ B g i ε A M n →
      physicalPrefixes P₁ B g = regularPrefixes P₁ B g i ε Y ∧
      (Progress P₁ B g ε ↔ Continues P₁ B g i ε Y) := by
  obtain ⟨Y,hY,hh⟩ := matching_prefixes i δ hd K A M
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh] with ε h
  intro P₁ B f g n hf hm hn ha
  have he : physicalPrefixes P₁ B g = regularPrefixes P₁ B g i ε Y := by
    refine Subset.antisymm ?_ regular_is_physical
    intro t ht
    obtain ⟨ht',hs,hr⟩ := ht
    have hb : MatchesFace B f (through B t ht') g := ⟨hm.time,hm.cell,hm.state_germ⟩
    have hu := h hf hb hn hs (fun s hw hl hT => ha.prefix hw.1
      (physical_previous (t := t) ⟨ht',hs,hr⟩ hw) hl hT)
    exact ⟨ht',hu.2.trace,hr⟩
  exact ⟨he,by unfold Progress Continues; rw [he]⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
