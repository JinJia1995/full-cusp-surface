import MHDFourCusp.HighGraph

/-!
# One compact set for the two centered graph jets

The first coordinate of the augmented field is the original state.
The spatial derivatives of its second coordinate carry the weight
j/ε. Their projection therefore approaches the fixed axial jet.
We first find a radius on which the pressure denominator stays
nonzero and the recovery map is smooth. Intersecting the inverse
image of this ball with a bound for the whole augmented jet also
controls the time column in the formula for the position.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology Set FromGraph
open MHD
open MHD.PressureWord (Point normalIndex Q pack)
open MHD.PressureRows (db SpatialJet CartesianJet pressureX pressureX_continuous input
  input_continuous tilt complete complete_b atJet)
open Cartesian (e)
open scoped ContDiff

abbrev FullJet := (State × State) × (PressureWord.Index → State × State)

private theorem read_regular (i : Family) (w : SpatialJet)
    (hp : pressureX (fixedSelection i).e.ℓ (complete w) ≠ 0)
    (hr : ContDiffAt ℝ ∞ (fixedSelection i).e.vector
      (input (fixedSelection i).e.ℓ (complete w))) :
    ContDiffAt ℝ ∞ (readJet i) w := by
  let a := fixedSelection i
  let v := complete w
  have hc : ContDiffAt ℝ ∞ (fun q : CartesianJet => q) v := contDiffAt_id
  have hd (p : Point) : ContDiffAt ℝ ∞ (fun q : CartesianJet => q.2 p) v :=
    hc.snd.clm_apply contDiffAt_const
  have hx : ContDiffAt ℝ ∞ (pressureX a.e.ℓ) v :=
    a.e.ℓ.contDiff.contDiffAt.comp _ (hd db)
  have ht : ContDiffAt ℝ ∞ (tilt a.e.ℓ) v := contDiffAt_pi.mpr fun j =>
    (a.e.ℓ.contDiff.contDiffAt.comp v (hd (PressureRows.dy j))).neg.div hx hp
  have hv : ContDiffAt ℝ ∞ (fun q => a.e.vector (input a.e.ℓ q)) v :=
    hr.comp v (hc.fst.prodMk ht)
  have hs : ContDiffAt ℝ ∞ (fun q => pack (atJet a.e q)) v :=
    hc.fst.prodMk (((hx.inv hp).prodMk ht).prodMk (((hd db).sub (hx.smul hv)).prodMk
      (contDiffAt_pi.mpr fun j => (hd (PressureRows.dy j)).add
        ((contDiffAt_pi.mp ht j).smul (hd db)))))
  exact hs.comp (f := complete) w complete_smooth.contDiffAt

theorem read_near_axis (i : Family) :
    ∀ᶠ w in 𝓝 (fixedSelection i).axisJet,
      pressureX (fixedSelection i).e.ℓ (complete w) ≠ 0 ∧ ContDiffAt ℝ ∞ (readJet i) w := by
  let a := fixedSelection i
  have hp : pressureX a.e.ℓ (complete a.axisJet) ≠ 0 := a.axis_pressure.trans_ne one_ne_zero
  have hx := ((pressureX_continuous a.e.ℓ).comp complete_smooth.continuous).continuousAt
    (x := a.axisJet)
  have hi : input a.e.ℓ (complete a.axisJet) = (rest,0) := by
    refine Prod.ext rfl ?_
    funext j
    change tilt a.e.ℓ (complete a.axisJet) j = 0
    simp only [tilt,a.axis_y,Pi.zero_apply,neg_zero,zero_div]
  have ht : Tendsto (input a.e.ℓ ∘ complete) (𝓝 a.axisJet) (𝓝 (rest,0)) := by
    rw [← hi]
    exact (input_continuous hp).tendsto.comp complete_smooth.continuous.continuousAt
  filter_upwards [hx.eventually (eventually_ne_nhds hp),ht.eventually a.branch.smooth]
    with w hw h
  exact ⟨hw,read_regular i w hw h.2.1⟩

structure GraphRange (i : Family) (S : Set FullJet) : Prop where
  compact : IsCompact S
  den : ∀ v ∈ S, (symbols i).ℓ (v.2 normalIndex) ≠ 0
  read : ∀ v ∈ S, ContDiffAt ℝ ∞ (readJet i ∘ spatial) v

theorem graph_radius (i : Family) :
    ∃ δ > (0:ℝ), ∀ M : ℝ, ∃ S, GraphRange i S ∧
      ∀ v : FullJet, ‖v‖ ≤ M → dist (spatial v) (fixedSelection i).axisJet < δ → v ∈ S := by
  let a := fixedSelection i
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (read_near_axis i)
  refine ⟨δ,hδ,fun M =>
    ⟨Metric.closedBall (0 : FullJet) M ∩ spatial ⁻¹' Metric.closedBall a.axisJet δ,
    ⟨(isCompact_closedBall _ _).inter_right
      (Metric.isClosed_closedBall.preimage spatial_smooth.continuous),?_,?_⟩,?_⟩⟩
  · intro v hv
    have hp := (hs hv.2).1
    rw [pressureX,complete_b] at hp
    exact hp
  · exact fun v hv => (hs hv.2).2.comp v spatial_smooth.contDiffAt
  · intro v hv hw
    exact ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]),Metric.mem_closedBall.mpr hw.le⟩

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
