import MHDFourCusp.HighLiftCompare
import MHDFourCusp.HighGraphSpatial

/-!
# Range of the graph jets at the two centers

The closeness test involves only the projected spatial derivatives.
The uniform bound on the full four-dimensional jet comes from the
comparison in physical space. The radius for the former test can be
chosen before this bound is known.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology Set FromGraph
open MHD Regional
open MHD.PressureWord (Point state)
open Cartesian (e)
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

def actualState (c : Sample i ρ L B) :=
  convert c.ε (c.J c.p) ∘ state c.f ∘ rescale c.target (radius c.ε) (c.J c.p)

def planeStateScaled (c : Sample i ρ L B) :=
  convert c.ε (c.J c.p) ∘ (planeState c.w ∘ planeProj) ∘ rescale c.p (radius c.ε) (c.J c.p)

theorem centered_ranges (i : Family) (ρ L B : ℝ) :
    ∃ W ∈ 𝓝[>] (0:ℝ), ∀ {I : Type} (c : I → Sample i ρ L B),
      (∀ k, (c k).ε ∈ W) → ∀ {δ : I → ℝ} {n : ℕ},
      Entry.Jet e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) (n+1)
        (fun k => actual (c k)) (fun k => plane (c k)) →
      ∃ S, GraphRange i S ∧
        (∀ k, physicalJet e (actual (c k)) 0 ∈ S) ∧
        (∀ k, physicalJet e (plane (c k)) 0 ∈ S) := by
  obtain ⟨d,hd,hs⟩ := graph_radius i
  have ha := (Sample.actual_limit (i := i) (ρ := ρ) (L := L) (B := B)).eventually
    (Metric.ball_mem_nhds _ hd)
  have hb := (Sample.tend_anchor (i := i) (ρ := ρ) (L := L) (B := B)).eventually
    (Metric.ball_mem_nhds _ hd)
  obtain ⟨W,hW,hw⟩ := ha.and hb
  refine ⟨W,hW,?_⟩
  intro I c hc δ n h
  obtain ⟨M,_,hm⟩ := physical_first h
  obtain ⟨S,hS,hmem⟩ := hs M
  refine ⟨S,hS,fun k => hmem _ ((hm k).2.1 (by omega)) ?_,
    fun k => hmem _ (hm k).1 ?_⟩
  · rw [spatial_actual]
    exact (hw (show (c k).ε ∈ W from hc k)).1
  · rw [spatial_plane]
    exact (hw (show (c k).ε ∈ W from hc k)).2

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
