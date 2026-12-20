import TerminalClosedFiberLimit

namespace Cusp.TerminalUpgrade
open Set Filter Cusp.Frame
open scoped Topology

/-- Differentiating the verified relation Φ_a = J in the label variable
identifies the coefficient of the cubic with the second spacing jet. -/
theorem third_position_eq_spacing_second {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {I : Set ℝ} (ho : IsOpen I)
    {G : ℝ → Fin 5 → Q ι E × ℝ}
    (deriv : ∀ (j : ℕ) (hj : j < 4), ∀ p ∈ I,
      HasDerivAt (fun u => G u ⟨j,by omega⟩) (G p ⟨j+1,by omega⟩) p)
    (id : ∀ p ∈ I, (G p 1).2 = (G p 0).1.2.1.1) :
    ∀ p ∈ I, (G p 3).2 = (G p 2).1.2.1.1 := by
  have first (p : ℝ) (hp : p ∈ I) : (G p 2).2 = (G p 1).1.2.1.1 := by
    have hP : HasDerivAt (fun x => (G x 1).2) (G p 2).2 p := (deriv 1 (by decide) p hp).snd
    have hJ := (deriv 0 (by decide) p hp).fst.snd.fst.fst
    exact (hP.congr_of_eventuallyEq ((show ∀ᶠ x in 𝓝 p, x ∈ I from ho.mem_nhds hp).mono fun v hv => (id v hv).symm)).unique hJ
  intro p hp
  have hP : HasDerivAt (fun x => (G x 2).2) (G p 3).2 p := (deriv 2 (by decide) p hp).snd
  have hJ := (deriv 1 (by decide) p hp).fst.snd.fst.fst
  exact (hP.congr_of_eventuallyEq ((show ∀ᶠ x in 𝓝 p, x ∈ I from ho.mem_nhds hp).mono fun v hv => (first v hv).symm)).unique hJ

end Cusp.TerminalUpgrade
#print axioms Cusp.TerminalUpgrade.third_position_eq_spacing_second
