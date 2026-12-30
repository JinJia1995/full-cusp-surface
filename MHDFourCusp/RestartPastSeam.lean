import MHDFourCusp.RestartTimePaste

/-! Extend a Cauchy prefix by a periodic chart that is only defined as a
regular physical chart on the new strip, including the joining slice.
It need not represent the Cauchy development before that slice. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)
open scoped Topology

theorem physical_prefix_paste_new_strip {P : FullBoundary.Problem 2 State} {B : Box}
    {g k : PressureRows.Chart} {a T T' : ℝ}
    (hT : T ∈ physicalPrefixes P B g) (ha : B.start < a) (hL : a ≤ T)
    (hR : a ≤ T') (hu : g.u = k.u) (he : g.e = k.e)
    (hPer : ∀ j, Function.Periodic k.Φ (B.shift j))
    (hSeam : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event a z)] k.Φ)
    (hNew : ∀ s ∈ Icc a T', ∀ z : Top.Cell B,
      Smooth k (event s z) ∧ ∃ d : Development P, k.graph (event s z) ∈ d.dom ∧
        k.u =ᶠ[𝓝 (k.graph (event s z))] d.sol) :
    T' ∈ physicalPrefixes P B (timePaste a g k) := by
  obtain ⟨_,h,hp⟩ := hT
  let v := timePaste a g k
  have hTime (s : ℝ) (z : PressureEnergy.Space) : Cartesian.time 2 (event s z) = s := by
    rw [space_event,FullAtlas.time_event]
  have hAt (s : ℝ) (hs : s ∈ Icc B.start T') (z : Top.Cell B) :
      Smooth v (event s z) ∧ ∃ d : Development P, v.graph (event s z) ∈ d.dom ∧
        v.u =ᶠ[𝓝 (v.graph (event s z))] d.sol := by
    by_cases ht : s < a
    · have hsT : s ∈ Icc B.start T := ⟨hs.1,ht.le.trans hL⟩
      have hg : SameChartGerm g v (event s z) :=
        ⟨rfl,timePaste_left_germ _ _ (by rwa [hTime]),EventuallyEq.rfl⟩
      obtain ⟨d,hD,hd⟩ := hp s hsT z
      refine ⟨hg.smooth (h.smooth s hsT z z.property),d,?_⟩
      rw [hg.graph.eq_of_nhds]
      exact ⟨hD,hd⟩
    · have hsk : s ∈ Icc a T' := ⟨le_of_not_gt ht,hs.2⟩
      have hi : v.Φ =ᶠ[𝓝 (event s z)] k.Φ := by
        rcases hsk.1.eq_or_lt with hsa|hsa
        · rw [← hsa]
          exact timePaste_seam_germ (hSeam z z.property)
        · exact timePaste_right_germ _ _ (by rwa [hTime])
      have hk : SameChartGerm k v (event s z) :=
        ⟨he,hi,show g.u =ᶠ[𝓝 (k.graph (event s z))] k.u from hu.eventuallyEq⟩
      obtain ⟨hsmooth,d,hD,hd⟩ := hNew s hsk z
      refine ⟨hk.smooth hsmooth,d,?_⟩
      rw [hk.graph.eq_of_nhds]
      exact ⟨hD,hk.field.trans hd⟩
  refine ⟨ha.le.trans hR,⟨fun s hs z hz => (hAt s hs ⟨z,hz⟩).1,
    fun _ _ _ _ => contDiffAt_id,h.solution,?_⟩,fun s hs z => (hAt s hs z).2⟩
  intro j p
  change (if Cartesian.time 2 (p+B.shift j) ≤ a then g.Φ (p+B.shift j) else k.Φ (p+B.shift j)) =
    (if Cartesian.time 2 p ≤ a then g.Φ p else k.Φ p)
  have hg : g.Φ (p+B.shift j) = g.Φ p := h.coordinate j p
  rw [time_shift_pressure,hg,hPer j p]

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_paste_new_strip
