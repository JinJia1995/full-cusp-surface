import MHDFourCusp.HighMassBridge
import MHDFourCusp.HighRateBarrier
import MHDFourCusp.HighRestrictionMass

/-!
# Recovering the compact range from the running energy

The coefficient comparison is available on a fixed compact set.
We take the first time at which the change of the unscaled state
has norm twice the allowed drift. Through that time the comparison
applies by the margin on the incoming face. The trace estimate
then improves the bound by a factor of two.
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

def Reserve (b : Box) (f : PressureRows.Chart) (ε κ R : ℝ) :=
  ∀ z ∈ Icc b.lo b.hi, ∀ w : Q, ‖w - state f (event b.start z)‖ ≤ 2*ε^5 →
    normalized ε w ∈ rangeSet κ R

theorem Reserve.transfer (h : Reserve B g ε κ R) (hm : MatchesFace B g b f) :
    Reserve b f ε κ R := by
  intro z hz w hw
  have h₀ : state f (event b.start z) = state g (event B.start z) :=
    Restriction.jets hm z hz []
  rw [h₀] at hw
  exact h z (hm.cell ▸ hz) w hw

structure Running (b : Box) (f : PressureRows.Chart) (v : ℝ → ℝ) (δ A M ν l c L ε : ℝ)
    (n : ℕ) : Prop where
  left : b.lo = bottom δ
  right : b.hi = top δ
  order : 16 ≤ n
  length : b.stop-b.start ≤ 2*ε^50
  bounds : Bounds b f v ν l c L
  collar : ∀ s ∈ Icc b.start b.stop, Sobolev.Collar b f n A s
  energy : ∀ s ∈ Icc b.start b.stop, Hierarchy.energy b f v ν n s ≤ M

theorem Running.restrict (h : Running b f v δ A M ν l c L ε n) {t : ℝ}
    (ht : t ∈ Icc b.start b.stop) :
    Running (through b t ht.1) f v δ A M ν l c L ε n :=
  ⟨h.left,h.right,h.order,(sub_le_sub_right ht.2 _).trans h.length,
    Restriction.bounds h.bounds ht,Restriction.collar h.collar ht,
    fun s hs => h.energy s ⟨hs.1,hs.2.trans ht.2⟩⟩

theorem Bridge.in_range (p : Bridge i δ A C M Y ε) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (mc : MassControl i κ R C)
    (a : Running b f v δ A M ν l c L ε n)
    (h : Top.Tube b f v rest r E D (fraction i*ε))
    (hk : b.On (fun z => normalized ε (state f z) ∈ rangeSet κ R)) :
    TerminalTrace.Controlled b f (fraction i*ε) (Y/ε) ∧
    ∀ z : Top.Cell b, ‖state f (event b.stop z) - state f (event b.start z)‖ ≤ ε^5 := by
  have h' : Top.Tube b f v rest κ E D (fraction i*ε) :=
    {h with close := fun s hs z hz => (hk s hs z hz).2}
  obtain ⟨hc,hm⟩ := p he hu a.left a.right a.order a.length hf mc h' a.bounds hk a.collar a.energy
  exact ⟨hc,fun z => hm z [] (by decide)⟩

end MHDFourCusp.Terminal.EntranceCell
end
