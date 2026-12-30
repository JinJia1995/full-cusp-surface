import MHDFourCusp.ClockVariationCell
import MHDFourCusp.CylinderBounds
import MHDFourCusp.TiltedLowerClockScale

/-!
# Entrance boxes independent of the high-order energy estimate

The physical atlas and the tilted energy calculation use exactly these
boxes. Clock profiles are tested on a fixed compact parent set.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event Space)
open MHDFourCusp.Terminal.ClockVariation (box cutoff)
open scoped ContDiff

variable {ψ : Point → ℝ} {δ d s : ℝ}

/-- Use the cutoff of the actual label interval. In particular both
boundary values, as well as the two period inequalities, are inherited
from the same standard box, without rescaling a fixed cutoff. -/
def entryBox (hd : 0 < δ) (hs : 0 ≤ s) : Box :=
  { box 0 0 hd with start := 0, stop := s, time := hs }

theorem entryBox_cutoff (hd : 0 < δ) (hs : 0 ≤ s) :
    (entryBox hd hs).χ = cutoff δ := rfl

/-- A single compact set for all sufficiently narrow cells and all
tilted times from zero to one. The profile and clock estimates on
this set can therefore be fixed before the amplitude. -/
def entryParent (d : ℝ) : Set Point :=
  (fun p : ℝ × Space => event p.1 p.2) '' (Icc (0:ℝ) 1 ×ˢ CartesianEnergy.cell d)

theorem entryParent_compact (d : ℝ) : IsCompact (entryParent d) := by
  have hc : IsCompact (CartesianEnergy.cell d) := isCompact_Icc
  have he : Continuous (fun p : ℝ × Space => event p.1 p.2) :=
    (continuous_fst.smul continuous_const).add ((Cartesian.spatial 2).continuous.comp continuous_snd)
  exact (isCompact_Icc.prod hc).image he

theorem entryBox_on_parent (hd : 0 < δ) (hs : 0 ≤ s) (hr : δ ≤ d) (hs₁ : s ≤ 1) :
    (entryBox hd hs).On (fun x => x ∈ entryParent d) := by
  intro t ht z hz
  exact ⟨(t,z),⟨⟨ht.1,ht.2.trans hs₁⟩,CartesianEnergy.cells hr hz⟩,rfl⟩

/-- Use the parent cell before choosing the shrinking aperture or the clock. -/
theorem entry_profile_bound_family (Ξ : ClockProfiles) (d : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ ψ, Ξ.Mem ψ → ∀ δ ≤ d, ∀ z ∈ CartesianEnergy.cell δ,
      |ψ (event 0 z)| ≤ G := by
  obtain ⟨C,hC,all⟩ := Ξ.bound (entryParent_compact d)
  refine ⟨C,hC,?_⟩
  intro ψ mem δ hδ z hz
  have he : event 0 z ∈ entryParent d :=
    ⟨(0,z),⟨⟨le_rfl,zero_le_one⟩,CartesianEnergy.cells hδ hz⟩,rfl⟩
  rw [← Real.norm_eq_abs]
  exact all ψ mem _ he

theorem entry_profile_bound (d : ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ δ ≤ d, ∀ z ∈ CartesianEnergy.cell δ, |ψ (event 0 z)| ≤ G := by
  obtain ⟨G,hG,bound⟩ := entry_profile_bound_family (.fixed ψ hψ) d
  exact ⟨G,hG,bound ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.entry_profile_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.entryBox_on_parent
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.entry_profile_bound_family
