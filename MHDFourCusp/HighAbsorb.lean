import MHDFourCusp.HighReserve

/-!
# Removing the normalized range from the energy test

A single comparison constant works on every prefix. In this
argument the a priori radius and derivative bound supplied by
smoothness may be arbitrarily large. The compact set used for
the mass comparison is recovered from the incoming face.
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

theorem Bridge.absorb (p : Bridge i δ A C M Y ε) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (mc : MassControl i κ R C)
    (a : Running b f v δ A M ν l c L ε n)
    (h : Top.Tube b f v rest r E D (fraction i*ε)) (h₀ : Reserve b f ε κ R) :
    b.On (fun z => normalized ε (state f z) ∈ rangeSet κ R) := by
  let F := fun (s : ℝ) (z : Top.Cell b) =>
    ‖state f (event s z) - state f (event b.start z)‖
  have hc : ContinuousOn (fun w : ℝ × Top.Cell b => F w.1 w.2)
      (Icc b.start b.stop ×ˢ univ) := by
    rintro ⟨s,z⟩ ⟨hs,_⟩
    have h₁ : Continuous fun w : ℝ × Top.Cell b => event w.1 w.2 :=
      Box.event_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h₂ : Continuous fun w : ℝ × Top.Cell b => event b.start w.2 :=
      Box.event_cont.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
    have hx := (h.smooth s hs z z.property).packed.continuousAt
    have hy := (h.smooth b.start (left_mem_Icc.mpr b.time) z z.property).packed.continuousAt
    exact ((hx.comp (x := (s,z)) (f := fun w : ℝ × Top.Cell b => event w.1 w.2)
      h₁.continuousAt).sub (hy.comp (x := (s,z))
      (f := fun w : ℝ × Top.Cell b => event b.start w.2) h₂.continuousAt)).norm.continuousWithinAt
  have hinit : ∀ z, F b.start z ∈ Iio (2*ε^5) := by
    intro z
    simp only [F,sub_self,norm_zero,mem_Iio]
    positivity
  have himp (t : ℝ) (ht : t ∈ Icc b.start b.stop)
      (hh : ∀ s ∈ Icc b.start t, ∀ z, F s z ∈ Iic (2*ε^5)) :
      ∀ z, F t z ∈ Iio (2*ε^5) := by
    have hk : (through b t ht.1).On
        (fun z => normalized ε (state f z) ∈ rangeSet κ R) :=
      fun s hs z hz => h₀ z hz _ (hh s hs ⟨z,hz⟩)
    have hd := (p.in_range he hu hf mc (a.restrict ht) (Restriction.tube h ht) hk).2
    intro z
    exact lt_of_le_of_lt (hd z) (by linarith only [pow_pos he 5])
  have ht := Compression.first_contact (F := F) hc isOpen_Iio isClosed_Iic
    Iio_subset_Iic_self hinit himp
  exact fun s hs z hz => h₀ z hz _ (le_of_lt (ht s hs ⟨z,hz⟩))

theorem Bridge.recover (p : Bridge i δ A C M Y ε) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (mc : MassControl i κ R C)
    (a : Running b f v δ A M ν l c L ε n)
    (h : Top.Tube b f v rest r E D (fraction i*ε)) (h₀ : Reserve b f ε κ R) :
    ∀ s ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b f n s ≤ C*M := by
  have hk := p.absorb he hu hf mc a h h₀
  have h' : Top.Tube b f v rest κ E D (fraction i*ε) :=
    {h with close := fun s hs z hz => (hk s hs z hz).2}
  exact mc.direct_scaled he hu hf h' a.bounds hk a.energy

end MHDFourCusp.Terminal.EntranceCell
end
