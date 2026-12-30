import MHDFourCusp.SmallOrderData
import MHDFourCusp.PressureTracePrefix

/-!
# Restriction to closed regular prefixes

Changing the final time leaves the integration cell, periods and
cutoff fixed. The spacing minimum and the direct norm at a given
time are therefore unchanged. In particular, a single trace estimate
on a regular cell holds with the same constants on each prefix.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Restriction
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.PressureWord.TerminalTrace (through)
open ClockVariation

variable {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {u : State}
  {t r R D c A C Y δ T ε : ℝ} {n : ℕ}

theorem on_box {P : Point → Prop} (h : B.On P) (ht : t ∈ Icc B.start B.stop) :
    (through B t ht.1).On P :=
  fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩

theorem strip (h : Strip B f v) (ht : t ∈ Icc B.start B.stop) :
    Strip (through B t ht.1) f v :=
  ⟨on_box h.smooth ht,on_box h.cutoff ht,h.solution,h.coordinate⟩

theorem tube (h : Top.Tube B f v u r R D c) (ht : t ∈ Icc B.start B.stop) :
    Top.Tube (through B t ht.1) f v u r R D c :=
  ⟨strip h.toStrip ht,h.rate,on_box h.close ht,on_box h.bounded ht,
    on_box h.derivative ht,on_box h.upper ht,on_box h.falls ht,on_box h.narrow ht⟩

theorem direct (B : Box) (f : PressureRows.Chart) (n : ℕ)
    (ht : t ∈ Icc B.start B.stop) (s : ℝ) :
    Hierarchy.direct (through B t ht.1) f n s = Hierarchy.direct B f n s := rfl

theorem minimum (B : Box) (f : PressureRows.Chart) (ht : t ∈ Icc B.start B.stop) (s : ℝ) :
    Top.μ (through B t ht.1) f s = Top.μ B f s := rfl

theorem collar (hc : ∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s)
    (ht : t ∈ Icc B.start B.stop) :
    ∀ s ∈ Icc B.start t, Sobolev.Collar (through B t ht.1) f n A s :=
  fun s hs => hc s ⟨hs.1,hs.2.trans ht.2⟩

theorem fits (h : Fits ε T δ B) (ht : t ∈ Icc B.start B.stop) :
    Fits ε T δ (through B t ht.1) :=
  ⟨h.start,ht.2.trans_lt h.stop,h.left,h.right⟩

theorem face (h : MatchesFace b g B f) (ht : t ∈ Icc B.start B.stop) :
    MatchesFace b g (through B t ht.1) f :=
  ⟨h.time,h.cell,h.state_germ⟩

theorem same_face (B : Box) (f : PressureRows.Chart) (ht : t ∈ Icc B.start B.stop) :
    MatchesFace B f (through B t ht.1) f :=
  ⟨rfl,rfl,fun _ _ => Filter.EventuallyEq.rfl⟩

theorem second (h : Second B f D) (ht : t ∈ Icc B.start B.stop) :
    Second (through B t ht.1) f D := on_box h ht

theorem coefficient (h : Top.ControlledOn B f C) (ht : t ∈ Icc B.start B.stop) :
    Top.ControlledOn (through B t ht.1) f C := on_box h ht

theorem edge (h : Edge B f δ n A) (ht : t ∈ Icc B.start B.stop) :
    Edge (through B t ht.1) f δ n A :=
  fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩

theorem controlled (h : TerminalTrace.Controlled B f c Y) (ht : t ∈ Icc B.start B.stop) :
    TerminalTrace.Controlled (through B t ht.1) f c Y := by
  obtain ⟨v,u,r,R,D,A,M,C,n,hT,hn,he,hC,hc,hm,hy⟩ := h
  exact ⟨v,u,r,R,D,A,M,C,n,tube hT ht,hn,he,hC,collar hc ht,
    fun s hs => hm s ⟨hs.1,hs.2.trans ht.2⟩,hy⟩

theorem traces (h : TerminalTrace.Controlled B f c Y) (hb : B.start < B.stop) :
    TerminalTrace.Until B f c Y :=
  ⟨hb,fun _ ht => controlled h (Ico_subset_Icc_self ht)⟩

end MHDFourCusp.Terminal.EntranceCell.Restriction
end
