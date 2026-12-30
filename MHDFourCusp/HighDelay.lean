import MHDFourCusp.HighPrediction
import MHDFourCusp.HighRestrictionMass

/-!
# Remaining time from the incoming spacing and its time derivative

We use the time derivative at each individual label. In particular
the label minimizing the predicted delay is allowed to differ from
the label minimizing the spacing. Neither has to be unique.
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

open ClockVariation (fraction_pos)
open TerminalTrace (delay slopeAt)
open FullBoundary

theorem MatchesFace.delay_range (h : MatchesFace B f b g) :
    Set.range (delay b g) = Set.range (delay B f) := by
  have eq (z) (hz : z ∈ Icc b.lo b.hi) :
      delay b g ⟨z,hz⟩ = delay B f ⟨z,h.cell ▸ hz⟩ := by
    change ((jet [] (state g) (event b.start z)).2.1.1 /
      -(jet [none] (state g) (event b.start z)).2.1.1) =
      ((jet [] (state f) (event B.start z)).2.1.1 /
      -(jet [none] (state f) (event B.start z)).2.1.1)
    rw [Restriction.jets h z hz [],Restriction.jets h z hz [none]]
  ext t
  constructor
  · rintro ⟨⟨z,hz⟩,rfl⟩
    exact ⟨_,(eq z hz).symm⟩
  rintro ⟨⟨z,hz⟩,rfl⟩
  exact ⟨_,eq z (h.cell.symm ▸ hz)⟩

def delayCost (i : Family) (Y : ℝ) :=
  (2*Y / fraction i * Real.sqrt ((1+1/20)*fraction i*2))*2 / fraction i

theorem LastStrip.delay_estimate {P : Problem 2 State}
    (p : LastStrip i ε κ (Y/ε) P B f b g) (he : 0 < ε) (hy : 0 < Y)
    (hs : Strip B f id) (hμ : Top.μ B f B.start ≤ (51/50)*i.k*ε^51) :
    |sInf (Set.range (delay B f)) - (b.stop-b.start)| ≤
      delayCost i Y * ε^72 * Real.sqrt ε := by
  have hc := fraction_pos i
  have ht := p.duration he hs hμ
  have len : b.stop-b.start ≤ 2*ε^50 := by linarith only [ht,pow_pos he 50]
  have ng : TerminalTrace.NoGap b g := by
    rintro ⟨j,hj,hh⟩
    linarith only [p.restart j hj hh,ht,pow_pos he 50]
  rw [← p.agrees.delay_range]
  apply p.regular.first_delay ng len
  · unfold delayCost
    positivity
  rw [trace_radius_eq i Y he,Real.sqrt_mul (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left len (by positivity))
  unfold delayCost
  apply le_of_eq
  field_simp
  ring

end MHDFourCusp.Terminal.EntranceCell
end
