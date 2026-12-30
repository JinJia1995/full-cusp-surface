import MHDFourCusp.HighLiftRadius
import MHDFourCusp.HighLocalGraph

/-!
# Comparison in two centered graph coordinates

A first physical jet uses one derivative. Consequently a comparison
through order n+1 in physical space gives order n for every component
of the recovered pressure state and order n+1 for the position. The
position at the center vanishes for each of the two graphs. The
label formula compares its first derivatives, including the time
derivative. No equation for a global graph is used.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology Set FromGraph
open MHD
open MHD.PressureWord (Point normalIndex Q step)
open MHD.PressureRows (label)
open Cartesian (e)
open scoped ContDiff

variable {I : Type} {i : Family} {δ : I → ℝ} {n : ℕ}
  {u v : I → Point → State × State} {φ ψ : I → Point → ℝ}

theorem physical_first
    (h : Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1) u v) :
    Entry.Control δ (n+1) 1 (fun k => physicalJet e (u k) 0) (fun k => physicalJet e (v k) 0) := by
  have hd : Entry.Control δ (n+1) 1
      (fun k j => step j (u k) 0) (fun k j => step j (v k) 0) := by
    apply Entry.control_pi
    intro j
    exact (h.dir j (by unfold Entry.fee; split <;> omega)).value
  exact (h.value.mono (show 0 ≤ 1 by decide)).prod hd

def recovered (i : Family) (φ : Point → ℝ) (u : Point → State × State) : Point → Q :=
  (readJet i ∘ spatial) ∘ physicalJet e u ∘ graphMap e normalIndex label φ

private theorem graph_origin {φ : Point → ℝ} (h : φ 0 = 0) :
    graphMap e normalIndex label φ 0 = 0 := by simp [graphMap,h]

set_option maxHeartbeats 800000 in
theorem compare_on_graph
    (hu : ∀ k, ∀ᶠ z in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (u k) z)
    (hv : ∀ k, ∀ᶠ z in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (v k) z)
    (hφ : ∀ k, ∀ᶠ z in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (φ k) z)
    (hψ : ∀ k, ∀ᶠ z in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (ψ k) z)
    (hz : ∀ k, φ k 0 = 0) (hz' : ∀ k, ψ k 0 = 0)
    {S : Set FullJet} (hs : GraphRange i S)
    (here : ∀ k, physicalJet e (u k) 0 ∈ S)
    (there : ∀ k, physicalJet e (v k) 0 ∈ S)
    (hp : ∀ k j, step j (φ k) =ᶠ[𝓝 0]
      phiRate normalIndex label e (symbols i) j ∘ Entry.onGraph e normalIndex label φ u k)
    (hr : ∀ k j, step j (ψ k) =ᶠ[𝓝 0]
      phiRate normalIndex label e (symbols i) j ∘ Entry.onGraph e normalIndex label ψ v k)
    (h : Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1) u v) :
    Entry.Jet e none (fun _ => 0) (fun _ => 0) δ n 0 n n
      (fun k => recovered i (φ k) (u k)) (fun k => recovered i (ψ k) (v k)) ∧
    Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1) φ ψ := by
  have hu' (k) : Entry.onGraph e normalIndex label φ u k 0 ∈ S := by
    rw [Entry.onGraph,Function.comp_apply,graph_origin (hz k)]
    exact here k
  have hv' (k) : Entry.onGraph e normalIndex label ψ v k 0 ∈ S := by
    rw [Entry.onGraph,Function.comp_apply,graph_origin (hz' k)]
    exact there k
  have hφ' : (fun k => graphMap e normalIndex label (φ k) 0) = fun _ => 0 :=
    funext fun k => graph_origin (hz k)
  have hψ' : (fun k => graphMap e normalIndex label (ψ k) 0) = fun _ => 0 :=
    funext fun k => graph_origin (hz' k)
  have hn : n ≤ 2*n+1 := by omega
  have hg : Entry.Jet e none (fun _ => 0) (fun _ => 0) δ n 0 n n
      (Entry.onGraph e normalIndex label φ u) (Entry.onGraph e normalIndex label ψ v) := by
    apply Entry.first_on_graph
    intro α ha
    exact lift_words_local (x := fun _ => 0) (φ := φ) (ψ := ψ) (u := u) (v := v)
      (e := e) (a := normalIndex) (l := label) (b := symbols i) (t := none) (δ := δ)
      (fun k => by rw [graph_origin (hz k)]; exact hu k)
      (fun k => by rw [graph_origin (hz' k)]; exact hv k)
      hφ hψ hs.compact hu' hv' hs.den hp hr hn (by rw [hφ',hψ']; exact h) n α (by omega)
  refine ⟨hg.comp hn hs.compact hu' hv' hs.read,?_⟩
  refine Entry.jet_step (fun k => (hφ k).self_of_nhds) (fun k => (hψ k).self_of_nhds) ?_ ?_
  · exact ⟨0,le_rfl,fun k => by simp [hz,hz']⟩
  intro j _
  exact (hg.phi_rate (b := symbols i) hn hs.compact hu' hv' hs.den j
    (fun k => hp k j) (fun k => hr k j)).all_times

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
