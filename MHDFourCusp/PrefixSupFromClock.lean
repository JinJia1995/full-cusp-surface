import MHDFourCusp.PrefixSupOnReady
import MHDFourCusp.PressureTenthGain
import MHDFourCusp.PressureTrial

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box)
open Hierarchy (direct sliceSup)

theorem prefix_slice_sup_from_clock {i : Family}
    {κ R D D₂ A Λ : ℝ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c C F K L J₀ W c₁ : ℝ} {N : ℕ}
    (ready : k.Ready ψ b f ε c) (e : Sobolev.Embeds b C)
    (scale : ShortStrip.Scale (Top.μ b f) b.start (c*ε) W c₁ ε)
    (hε : ε ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : Closing.Collar b f N J₀ F)
    (hb : ∀ t ∈ Icc b.start b.stop, ε^2 * direct b f N t ≤ K)
    (hl : ∀ t ∈ Icc b.start b.stop, Sobolev.Low b f L t) :
    ∀ t ∈ Icc b.start b.stop,
      sliceSup b f N (max 1 (max L (Sobolev.factor b C F K * W ^ (1/10 : ℝ)))) t := by
  intro t ht
  exact prefix_slice_sup ready e scale.pos hε hC hK ht (hc.sob ht) (hb t ht) (hl t ht)
    (ShortStrip.tenth_gain ready.tube.clock scale hε ht)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end MHDFourCusp.Terminal.EntranceCell

end

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_slice_sup_from_clock
