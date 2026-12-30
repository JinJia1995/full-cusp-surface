import MHDFourCusp.HighLiftSmooth
import MHDFourCusp.HighGraphTransfer
import MHDFourCusp.HighPhysicalLocal

/-!
# From a comparison in physical space to the two pressure graphs

The two centers have the same physical position but generally have
different pressure labels. The dilation at each of them sends its
own center to zero. The formulas for the derivatives of the two
heights then have the same coefficients. This preserves the error
scale of the physical comparison.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology Set
open MHD
open Cartesian (e)
open scoped ContDiff

theorem graph_transfer (i : Family) (ρ L B : ℝ) :
    ∃ W ∈ 𝓝[>] (0:ℝ), ∀ {I : Type} (c : I → Sample i ρ L B),
      (∀ k, (c k).ε ∈ W) → ∀ {δ : I → ℝ} {n : ℕ},
      Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1)
        (fun k => actual (c k)) (fun k => plane (c k)) →
      Entry.Jet e none (fun _ => 0) (fun _ => 0) δ n 0 n n
        (fun k => actualState (c k)) (fun k => planeStateScaled (c k)) ∧
      Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1)
        (fun k => actualHeight (c k)) (fun k => planeHeight (c k)) := by
  obtain ⟨W,hW,hs⟩ := centered_ranges i ρ L B
  refine ⟨W,hW,?_⟩
  intro I c hc δ n h
  obtain ⟨S,hS,here,there⟩ := hs c hc h
  have hg := compare_on_graph (φ := fun k => actualHeight (c k))
    (ψ := fun k => planeHeight (c k)) (u := fun k => actual (c k)) (v := fun k => plane (c k))
    (fun k => actual_local (c k)) (fun k => plane_local (c k))
    (fun k => actualHeight_smooth (c k)) (fun k => planeHeight_smooth (c k))
    (fun k => height_zero _ _ _ _) (fun k => height_zero _ _ _ _) hS here there
    (fun k => actual_rate (c k)) (fun k => plane_rate (c k)) h
  exact ⟨hg.1.congr (fun k => actual_read (c k)) (fun k => plane_read (c k)),hg.2⟩

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
