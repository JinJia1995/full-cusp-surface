import MHDFourCusp.HighRateClose

/-!
# The length of a weakly compressed prefix

The bound at the initial face controls the length of any regular
prefix satisfying the weak compression inequalities. It also applies
to each trial prefix in the first contact argument. Thus one can
require the energy estimate only on intervals of length at most
2 ε⁵⁰ without imposing that length on the original regular strip.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Top (Tube μ)
open MHD.PressureWord.TerminalTrace (through Controlled)
open ClockVariation

variable {ε K Y : ℝ} {i : Family} {B : Box}
  {f : PressureRows.Chart} {v : ℝ → ℝ}

theorem duration {r R D : ℝ} (h : Tube B f v rest r R D (fraction i*ε))
    (h₀ : μ B f B.start ≤ (51/50)*i.k*ε^51) :
    B.stop-B.start < (51/49)*ε^50 := by
  have hd := h.clock
  let c := fraction i*ε
  have hv : μ B f B.stop + c*B.stop ≤ μ B f B.start + c*B.start := by
    refine Time.nonincrease (u := fun t => μ B f t + c*t) B.time
      (hd.cont.add (continuousOn_const.mul continuousOn_id)) ?_
    intro s hs
    obtain ⟨d,hd',hle⟩ := hd.falls s hs
    have hc : HasDerivAt (fun t => c*t) c s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
    exact ⟨d+c,hd'.add hc.hasDerivWithinAt,by change d ≤ -c at hle; linarith only [hle]⟩
  have hp := hd.pos B.stop (right_mem_Icc.mpr B.time)
  apply lt_of_mul_lt_mul_left _ h.rate.le
  unfold c fraction at *
  linarith only [hv,hp,h₀]

theorem InitialRate.close_short (h : InitialRate i B f ε K)
    (hs : Strip B f v) (he : 0 < ε) (hm : K*ε^2 + ε^5 < ε*i.k/50)
    (h₀ : μ B f B.start ≤ (51/50)*i.k*ε^51)
    (hy : TerminalTrace.radius (fraction i*ε) Y (2*ε^50) ≤ ε^5)
    (hctrl : ∀ t, ∀ ht : t ∈ Icc B.start B.stop, t-B.start ≤ 2*ε^50 →
      (∃ r R D, Tube (through B t ht.1) f v rest r R D (fraction i*ε)) →
      Controlled (through B t ht.1) f (fraction i*ε) Y) :
    B.stop-B.start < (51/49)*ε^50 ∧ ∃ r R D, Tube B f v rest r R D (fraction i*ε) := by
  have hb := h.close hs he hm (by
    intro t ht hT z hz
    obtain ⟨r,R,D,hb⟩ := hT
    have hl : t-B.start ≤ 2*ε^50 :=
      (duration hb h₀).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos he _).le)
    exact (prefix_change (hctrl t ht hl ⟨r,R,D,hb⟩) hl (α := [none]) (by decide) ⟨z,hz⟩).trans hy)
  obtain ⟨r,R,D,hb⟩ := hb
  exact ⟨duration hb h₀,r,R,D,hb⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
