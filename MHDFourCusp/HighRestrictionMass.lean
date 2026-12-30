import MHDFourCusp.HighRestriction

/-!
# Multiplier estimates on shorter intervals

All coefficient conditions are pointwise. On the initial face the
germs of the packed states agree, so every ordered derivative agrees
even when the two pressure charts have different domains of definition.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Restriction
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.TerminalTrace (through)

variable {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {s ν l c L : ℝ}

theorem bounds (h : Bounds B f v ν l c L) (hs : s ∈ Icc B.start B.stop) :
    Bounds (through B s hs.1) f v ν l c L :=
  ⟨h.test,h.small,h.positive,on_box h.speed hs,on_box h.slope hs,
    on_box h.amplitude hs,on_box h.growing hs,on_box h.compression hs⟩

theorem signs (h : Hierarchy.EndSigns B f L) (hs : s ∈ Icc B.start B.stop) :
    Hierarchy.EndSigns (through B s hs.1) f L :=
  ⟨h.pos,on_box h.upper hs,fun t ht => h.left t ⟨ht.1,ht.2.trans hs.2⟩,
    fun t ht => h.right t ⟨ht.1,ht.2.trans hs.2⟩⟩

theorem energy (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ) (ν : ℝ)
    (n : ℕ) (h : B.start ≤ s) (t : ℝ) :
    Hierarchy.energy (through B s h) f v ν n t = Hierarchy.energy B f v ν n t := rfl

theorem augmented (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ) (ν : ℝ)
    (n : ℕ) (h : B.start ≤ s) (t : ℝ) :
    Hierarchy.augmented (through B s h) f v ν n t = Hierarchy.augmented B f v ν n t := rfl

theorem damping (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ) (ν c c₀ : ℝ)
    (n : ℕ) (h : B.start ≤ s) (t : ℝ) :
    Hierarchy.damping (through B s h) f v ν c c₀ n t = Hierarchy.damping B f v ν c c₀ n t := rfl

theorem jets (h : MatchesFace B f b g) (z : PressureEnergy.Space) (hz : z ∈ Icc b.lo b.hi)
    (α : Word) :
    jet α (state g) (event b.start z) = jet α (state f) (event B.start z) := by
  rw [h.time]
  exact (jet_congr (h.state_germ z (h.cell ▸ hz)) α).eq_of_nhds

end MHDFourCusp.Terminal.EntranceCell.Restriction
end
