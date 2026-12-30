import MHDFourCusp.HighPhysical
import MHDFourCusp.HighLiftBounds
import MHDFourCusp.HighLiftTransfer

/-!
# Comparison of the centered entrance graphs to any prescribed order

Take n+1 physical derivatives and rescale the two graphs about their
own pressure labels. The comparison has error ε¹¹³ rⁿ for the packed
state through order n and for the centered height through order n+1,
where r = ε²⁰⁶. The theorem allows all admissible samples in a single
index family, including samples of different amplitudes.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology
open Cartesian (e)

theorem graph_jet (i : Family) (n : ℕ) (ρ L B r₀ : ℝ) (hr : 0 < r₀) :
    ∃ S ∈ 𝓝[>] (0:ℝ), ∀ {I : Type} (c : I → Sample i ρ L B),
      (∀ k, (c k).ε ∈ S) → (∀ k, (c k).r = r₀) →
      (∀ k, n+4 ≤ (c k).N) → (∀ k, 320+206*n ≤ (c k).q) →
      Entry.Jet e none (fun _ => 0) (fun _ => 0)
        (fun k => error n (c k).ε) n 0 n n
        (fun k => actualState (c k)) (fun k => planeStateScaled (c k)) ∧
      Entry.Jet e none (fun _ => 0) (fun _ => 0)
        (fun k => error n (c k).ε) (n+1) 0 (n+1) (n+1)
        (fun k => actualHeight (c k)) (fun k => planeHeight (c k)) := by
  obtain ⟨S,hS,hp⟩ := physical_jet (i := i) n ρ L B r₀ hr
  obtain ⟨W,hW,hg⟩ := graph_transfer i ρ L B
  refine ⟨S ∩ W,inter_mem hS hW,?_⟩
  intro I c hc h₀ hN hq
  exact hg c (fun k => (hc k).2) (hp c (fun k => (hc k).1) h₀ hN hq)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
