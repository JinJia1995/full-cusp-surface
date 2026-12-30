import MHDFourCusp.HighSlice
import MHDFourCusp.HighDirectBarrier
import MHDFourCusp.HighReserveFace

/-!
# An estimate of the increase on the last slice

A multiplier can be selected separately on each regular prefix.
Its initial energy is at most C W. If its increase is at most W,
the scaled direct energy is at most C (C W + W). The trial bound
on earlier slices is twice this quantity.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.CartesianEnergy (bottom top)
open LowerMatrix (normalized)
open ClockVariation (fraction)
open TerminalTrace (through)

variable {i : Family} {b B : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ}
  {κ E D ν l c L R ε C M Y σ δ A K r : ℝ} {n : ℕ}

open Compression
variable {P₁ : FullBoundary.Problem 2 State} {W : ℝ}

def ceiling (C W : ℝ) := C * (C*W + W)

theorem ceiling_ge (hC : 1 ≤ C) (hW : 0 < W) : W ≤ ceiling C W := by
  have hc := zero_lt_one.trans_le hC
  exact le_trans (le_add_of_nonneg_left (mul_pos hc hW).le)
    (le_mul_of_one_le_left (add_pos (mul_pos hc hW) hW).le hC)

def Increase (b : Box) (f : PressureRows.Chart) (n : ℕ) (W : ℝ) :=
  ∃ v ν l c L, ContDiff ℝ 1 v ∧ Bounds b f v ν l c L ∧
    Hierarchy.energy b f v ν n b.stop ≤ Hierarchy.energy b f v ν n b.start + W

theorem Increase.close (a : Increase b f n W) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (mc : MassControl i κ R C)
    (h : Top.Tube b f id rest r E D (fraction i*ε)) (h₀ : Reserve b f ε κ R)
    (hn : Near b f ε) (hW : SmallDensity.direct ε b f n b.start ≤ W) :
    ε^2 * Hierarchy.direct b f n b.stop ≤ ceiling C W := by
  obtain ⟨v,ν,l,c,L,hv,ha,hi⟩ := a
  have hk := h₀.on_near hn
  have h' : Top.Tube b f v rest κ E D (fraction i*ε) :=
    ⟨⟨h.smooth,fun _ _ _ _ => hv.contDiffAt,h.solution,h.coordinate⟩,h.rate,
      fun s hs z hz => (hk s hs z hz).2,h.bounded,h.derivative,h.upper,h.falls,h.narrow⟩
  have hc := zero_le_one.trans mc.one
  have ht := (mc.compare he hu hf h' ha hk n b.start (left_mem_Icc.mpr b.time)).forward
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left hW hc)
  exact (mc.recovery he hu hf h' ha hk n (right_mem_Icc.mpr b.time)).trans
    (mul_le_mul_of_nonneg_left (hi.trans (add_le_add h₁ (le_refl W))) hc)

def TrialEstimate (P₁ : FullBoundary.Problem 2 State) (B : Box) (f : PressureRows.Chart)
    (i : Family) (ε A C W : ℝ) (n : ℕ) :=
  ∀ t, ∀ ht : B.start < t, t ∈ physicalPrefixes P₁ B f → t-B.start ≤ 2*ε^50 →
    (∃ r R D, Top.Tube (through B t ht.le) f id rest r R D (fraction i*ε)) →
    Near (through B t ht.le) f ε →
    (∀ s ∈ Icc B.start t, ε^2 * Hierarchy.direct B f n s ≤ 2*ceiling C W) →
    Sobolev.Collar B f n A t ∧ Increase (through B t ht.le) f n W

theorem TrialEstimate.local_bound
    (a : TrialEstimate P₁ B f i ε A C W n) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (mc : MassControl i κ R C) (h₀ : Reserve B f ε κ R)
    (hW : 0 < W) (hi : ∀ t, ∀ ht : B.start ≤ t,
      (through B t ht).On (Smooth f) →
      SmallDensity.direct ε B f n B.start ≤ W ∧ Sobolev.Collar B f n A B.start) :
    LocalBound P₁ B f i ε A (ceiling C W) n := by
  intro t ht hp hl hT hn
  obtain ⟨r,E,D,T⟩ := hT
  obtain ⟨hw,hc⟩ := hi t ht T.smooth
  have hpos := hW.trans_le (ceiling_ge mc.one hW)
  have hinit : ε^2 * Hierarchy.direct B f n B.start ≤ ceiling C W :=
    (SmallDensity.direct_bounds T he hu n (left_mem_Icc.mpr ht)).2.trans
      (hw.trans (ceiling_ge mc.one hW))
  have step (s : ℝ) (hs : s ∈ Icc B.start t)
      (ha : ∀ u ∈ Icc B.start s, ε^2 * Hierarchy.direct B f n u ≤ 2*ceiling C W) :
      Sobolev.Collar B f n A s ∧ ε^2 * Hierarchy.direct B f n s ≤ ceiling C W := by
    rcases hs.1.eq_or_lt with eq | lt
    · rw [← eq]
      exact ⟨hc,hinit⟩
    have Ts := Restriction.tube T hs
    have hns := hn.restrict hs
    obtain ⟨hs',hinc⟩ := a s lt (physical_previous hp hs)
      ((sub_le_sub_right hs.2 _).trans hl) ⟨r,E,D,Ts⟩ hns ha
    exact ⟨hs',hinc.close he hu hf mc Ts h₀ hns hw⟩
  have bound := direct_barrier (ε := ε) (n := n) T hpos hinit
    (fun s hs hh => (step s hs hh).2)
  exact step t (right_mem_Icc.mpr ht)
    (fun s hs => (bound s hs).trans (by linarith only [hpos]))

end MHDFourCusp.Terminal.EntranceCell
end
