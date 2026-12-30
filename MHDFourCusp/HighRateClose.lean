import MHDFourCusp.HighRateFace

/-!
# Closing the compression inequalities before the other bounds

To prove the strict rate bounds up to time t, we ask for a drift
estimate only when the closed inequalities hold through t. On such
a prefix J stays below one, so compactness supplies a temporary tube.
In particular the prefix estimate need not be available beyond the
hypothetical first time of contact.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Top (Tube dJ)
open MHD.PressureWord.TerminalTrace (through Controlled)
open ClockVariation

variable {ε K Y : ℝ} {i : Family} {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}

theorem InitialRate.improved (h : InitialRate i B f ε K)
    (hs : Strip B f v) (he : 0 < ε) (hm : K*ε^2 + ε^5 < ε*i.k/50)
    (hctrl : ∀ t, ∀ ht : t ∈ Icc B.start B.stop,
      (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
      ∀ z ∈ Icc B.lo B.hi,
        |jet [none] f.J (event t z) - jet [none] f.J (event B.start z)| ≤ ε^5) :
    B.On (fun x => -dJ f x .t ∈ inside (fraction i*ε)) := by
  apply Compression.strict hs
  · intro z hz
    exact h.strict hm hz (hs.smooth _ (left_mem_Icc.mpr B.time) z hz)
      (by rw [sub_self,abs_zero]; exact (pow_pos he _).le)
  intro t ht hf z hz
  have hw := tube_of_band (Restriction.strip hs ht) (mul_pos (fraction_pos i) he) h.upper hf
  exact h.strict hm hz (hs.smooth t ht z hz) (hctrl t ht hw z hz)

theorem InitialRate.close (h : InitialRate i B f ε K)
    (hs : Strip B f v) (he : 0 < ε) (hm : K*ε^2 + ε^5 < ε*i.k/50)
    (hctrl : ∀ t, ∀ ht : t ∈ Icc B.start B.stop,
      (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
      ∀ z ∈ Icc B.lo B.hi,
        |jet [none] f.J (event t z) - jet [none] f.J (event B.start z)| ≤ ε^5) :
    ∃ r R D, Tube B f v rest r R D (fraction i*ε) := by
  have hf := h.improved hs he hm hctrl
  exact tube_of_band hs (mul_pos (fraction_pos i) he) h.upper
    (fun t ht z hz => Ioo_subset_Icc_self (hf t ht z hz))

theorem InitialRate.close_controlled (h : InitialRate i B f ε K)
    (hs : Strip B f v) (he : 0 < ε) (hm : K*ε^2 + ε^5 < ε*i.k/50)
    (hl : B.stop-B.start ≤ 2*ε^50)
    (hy : TerminalTrace.radius (fraction i*ε) Y (2*ε^50) ≤ ε^5)
    (hctrl : ∀ t, ∀ ht : t ∈ Icc B.start B.stop,
      (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
      Controlled (through B t ht.1) f (fraction i*ε) Y) :
    ∃ r R D, Tube B f v rest r R D (fraction i*ε) := by
  refine h.close hs he hm ?_
  intro t ht hT z hz
  have hlen : t-B.start ≤ 2*ε^50 := (sub_le_sub_right ht.2 _).trans hl
  exact (prefix_change (hctrl t ht hT) hlen (α := [none]) (by decide) ⟨z,hz⟩).trans hy

end MHDFourCusp.Terminal.EntranceCell.Compression
end
