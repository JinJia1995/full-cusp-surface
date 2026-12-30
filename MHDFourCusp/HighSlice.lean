import MHDFourCusp.HighAbsorb
import MHDFourCusp.HighRateProgress
import MHDFourCusp.HighDriftBarrier

/-!
# Testing only the last slice while the low derivatives are close

Fix the collar and energy budgets before choosing the amplitude.
On each closed physical prefix it suffices to check the final slice,
and only if the compression stays in the closed interval and the
first thirteen derivatives have not moved by more than twice their
predicted drift. Both restrictions can then be removed.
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
variable {P₁ : FullBoundary.Problem 2 State}

theorem Near.restrict (h : Near b f ε) {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    Near (through b t ht.1) f ε :=
  fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩

theorem Reserve.on_near (h : Reserve b f ε κ R) (a : Near b f ε) :
    b.On (fun x => normalized ε (state f x) ∈ rangeSet κ R) :=
  fun s hs z hz => h z hz _ (a s hs ⟨z,hz⟩ [] (by decide))

def LocalBound (P₁ : FullBoundary.Problem 2 State) (B : Box) (f : PressureRows.Chart)
    (i : Family) (ε A M : ℝ) (n : ℕ) :=
  ∀ s, ∀ hs : B.start ≤ s, s ∈ physicalPrefixes P₁ B f → s-B.start ≤ 2*ε^50 →
    (∃ r R D, Top.Tube (through B s hs) f id rest r R D (fraction i*ε)) →
    Near (through B s hs) f ε →
    Sobolev.Collar B f n A s ∧ ε^2 * Hierarchy.direct B f n s ≤ M

theorem LocalBound.prefix (h : LocalBound P₁ B f i ε A M n)
    {t : ℝ} (ht : B.start ≤ t) (hp : t ∈ physicalPrefixes P₁ B f)
    (hl : t-B.start ≤ 2*ε^50)
    (hT : Top.Tube (through B t ht) f id rest r E D (fraction i*ε))
    (hn : Near (through B t ht) f ε) :
    Scaled (through B t ht) f n A M ε := by
  have hh (s) (hs : s ∈ Icc B.start t) :=
    h s hs.1 (physical_previous hp hs) ((sub_le_sub_right hs.2 _).trans hl)
      ⟨r,E,D,Restriction.tube hT (t := s) hs⟩ (hn.restrict (t := s) hs)
  exact ⟨fun s hs => (hh s hs).1,fun s hs => (hh s hs).2⟩

def CloseSlices (i : Family) (δ A M ε : ℝ) :=
  ∀ {P₁ : FullBoundary.Problem 2 State} {B : Box} {f : PressureRows.Chart} {n : ℕ},
    B.lo = bottom δ → B.hi = top δ → 16 ≤ n →
    LocalBound P₁ B f i ε A M n → SliceTest P₁ B f i ε A M n

theorem close_slices (i : Family) (δ A M : ℝ) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), CloseSlices i δ A M ε := by
  obtain ⟨Y,_,hY⟩ := trace_extensions_scaled δ hd A M
  filter_upwards [trace_radius_small i Y,Ioc_mem_nhdsGT zero_lt_one] with ε hr he
  intro P₁ B f n hl hh hn h t ht hp ht₁ hT
  refine h t ht hp ht₁ hT ?_
  obtain ⟨r,E,D,T⟩ := hT
  apply near_prefix T.toStrip he.1
  intro s hs hnear z α hα
  have Ts := Restriction.tube T hs
  have len : s-B.start ≤ 2*ε^50 := (sub_le_sub_right hs.2 _).trans ht₁
  have bd := h.prefix hs.1 (physical_previous hp hs) len Ts hnear
  have reg := hY (B := through B s hs.1) he.1 he.2 hl hh hn Ts bd.1 bd.2
  exact (trace_drift reg (t := s) (s := B.start) (right_mem_Icc.mpr hs.1)
    (left_mem_Icc.mpr hs.1) len z α hα).trans hr

end MHDFourCusp.Terminal.EntranceCell
end
