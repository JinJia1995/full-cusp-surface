import MHDFourCusp.HighGraph

/-!
# The two original graphs at a common physical point

We identify the pressure state on each graph with the state recovered
from its own physical jet. For the reference graph the known identity
uses a variable weight. Cancelling the invertible change of units
removes that weight before freezing the reference spacing at the center.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology FromGraph
open MHD
open MHD.PressureWord (Point normalIndex sideIndex step)
open MHD.PressureRows (label db SpatialJet)
open Cartesian (e)
open scoped ContDiff
open MHD.PressureWord (state Q pack)
open MHD.PressureRows (jetAt atJet forward)
open Regional (planeProj)

/-- The label origin disappears on centering. The two original
centers in label space may differ. -/
structure GraphData (i : Family) (ε : ℝ) (p z : Point)
    (U : Point → State) (Φ : Point → ℝ) (V : Point → Q) : Prop where
  field : ContDiffAt ℝ ∞ U z
  graph : ContDiffAt ℝ ∞ Φ p
  center : graphMap e normalIndex label Φ p = z
  levels : ∀ᶠ b in 𝓝 p,
    (branch i ε).ℓ (U (graphMap e normalIndex label Φ b)) - (branch i ε).ℓ (U z) =
      label b - label p
  read : ∀ᶠ b in 𝓝 p,
    pack (atJet (branch i ε) (jetAt U (graphMap e normalIndex label Φ b))) = V b

private theorem convert_injective {ε j : ℝ} (he : 0 < ε) (hj : 0 < j) :
    Function.Injective (convert ε j) := by
  let restore (v : Q) : Q := (v.1,(j * v.2.1.1,v.2.1.2),(j/ε)⁻¹ • v.2.2)
  have h : Function.LeftInverse restore (convert ε j) := by
    intro v
    unfold restore convert
    simp only [mul_inv_cancel_left₀ hj.ne',inv_smul_smul₀ (div_pos hj he).ne']
  exact h.injective

variable {i : Family} {ρ L B : ℝ} (c : Sample i ρ L B)

theorem actual_data : GraphData i c.ε c.target c.z c.u.sol c.f.Φ (state c.f) := by
  have hpoint : PressureWord.Smooth c.f c.target := c.point
  have hcenter : c.f.graph c.target = c.z := c.graph.trans c.G_point
  have ht : Tendsto c.f.graph (𝓝 c.target) (𝓝 (c.G c.p)) := by
    rw [← c.graph]
    exact hpoint.valid.graph_smooth.continuousAt
  have hp : c.f.Patch c.w.origin (c.G c.p) := by
    rw [← c.graph]
    exact c.gap.toPatch
  have hr := hp.right
  rw [c.to_new.self_of_nhds,c.H_center] at hr
  have hl : ∀ᶠ b in 𝓝 c.target,
      c.f.e.ℓ (c.u.sol (c.f.graph b)) - c.w.origin = label b := by
    filter_upwards [ht.eventually c.physical_eq,hr] with b hu hb
    rw [← hu,← PressureRows.forward_label,hb]
  refine ⟨c.close.smooth,hpoint.graph,hcenter,?_,?_⟩
  · have hc := hl.self_of_nhds
    rw [hcenter] at hc
    filter_upwards [hl] with b hb
    change c.f.e.ℓ (c.u.sol (c.f.graph b)) - c.f.e.ℓ (c.u.sol c.z) = _
    rw [← hb,← hc]
    ring
  filter_upwards [hr,ht.eventually hp.nearby,ht.eventually c.physical_eq.eventuallyEq_nhds]
    with b hb hh hu
  have hm := hh.data_eq
  rw [hb,jet_germ hu] at hm
  exact congrArg pack hm.symm

theorem plane_data :
    GraphData i c.ε c.p c.z c.d.sol (c.w.Φ ∘ planeProj) (planeState c.w ∘ planeProj) := by
  have hΦ : ContDiffAt ℝ ∞ c.w.Φ (planeProj c.p) := by
    rw [c.proj]
    exact (c.w.smooth_Φ c.v c.box).contDiffAt c.inside
  refine ⟨c.plane.1,hΦ.comp c.p planeProj.contDiff.contDiffAt,c.G_point,?_,?_⟩
  · have hl : ∀ᶠ b in 𝓝 c.p, (branch i c.ε).ℓ (c.d.sol (c.G b)) - c.w.origin = label b := by
      filter_upwards [c.near_proj,c.plane_value] with b hv hd
      rw [signed i c.pos,hd,Window.origin,← map_sub,c.w.normalization hv]
      rfl
    have hc := hl.self_of_nhds
    rw [c.G_point] at hc
    filter_upwards [hl] with b hb
    change (branch i c.ε).ℓ (c.d.sol (c.G b)) - (branch i c.ε).ℓ (c.d.sol c.z) = _
    rw [← hb,← hc]
    ring
  filter_upwards [c.J_near,c.read_reference] with b hj hb
  apply convert_injective c.pos hj
  exact (read_at i c.pos hj _).symm.trans hb

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
