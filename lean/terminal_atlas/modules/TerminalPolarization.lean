import GraphCompression

namespace Cusp.TerminalUpgrade

open Filter Cusp.Normal Cusp.Frame
open scoped Topology

/-- At zero terminal spacing the regular derivative contribution J • V
vanishes. The coefficient vector is the actual selected polarization. -/
theorem terminal_polarization {ι E β : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Filter β} [L.NeBot] {b : Symbols ι E}
    {q : β → Q ι E} {Q₀ : Q ι E} {D : β → E} {D₀ : E}
    (hq : Tendsto q L (𝓝 Q₀)) (hd : Tendsto D L (𝓝 D₀))
    (hR : ContinuousAt b.R (Symbols.uk Q₀)) (hzero : Q₀.2.1.1 = 0)
    (hid : ∀ᶠ i in L, D i = b.R (Symbols.uk (q i)) + (q i).2.1.1 • (q i).2.2.1) :
    D₀ = b.R (Symbols.uk Q₀) := by
  have cuk : Continuous (Symbols.uk (ι := ι) (E := E)) :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have huk : Tendsto (fun i => Symbols.uk (q i)) L (𝓝 (Symbols.uk Q₀)) :=
    (cuk.tendsto Q₀).comp hq
  have hr := hR.tendsto.comp huk
  have cjv : Continuous (fun y : Q ι E => y.2.1.1 • y.2.2.1) :=
    continuous_snd.fst.fst.smul continuous_snd.snd.fst
  have hJV := (cjv.tendsto Q₀).comp hq
  have hsum := hr.add hJV
  rw [hzero,zero_smul,add_zero] at hsum
  exact tendsto_nhds_unique_of_eventuallyEq hd hsum hid

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.terminal_polarization
