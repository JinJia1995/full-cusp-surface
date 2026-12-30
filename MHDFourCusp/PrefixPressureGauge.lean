import MHDFourCusp.PressureCommutator
import MHDFourCusp.LocalPressure
import Mathlib.Topology.Germ

/-! The pressure chart has one additive label constant on a connected
prefix. A restart must use that same constant; it does not solve an
independent characteristic graph evolution. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart forward label)
open PressureEnergy (Box Space event)
open scoped Topology

theorem Strip.fixed_gauge {b : Box} {q : Chart} {v : ℝ → ℝ}
    (h : Strip b q v) : ∃ c : ℝ,
    b.On (fun z => ∀ᶠ w in 𝓝 z, q.e.ℓ (q.U w) = label w + c) := by
  let Q := Icc b.start b.stop ×ˢ Icc b.lo b.hi
  let a : ℝ × Space := (b.start,b.lo)
  let h₀ : ℝ × Space → ℝ := fun p => q.e.ℓ (q.U (event p.1 p.2)) - label (event p.1 p.2)
  have aQ : a ∈ Q := ⟨left_mem_Icc.mpr b.time,left_mem_Icc.mpr b.sides⟩
  have hQ : IsPreconnected Q :=
    isPreconnected_Icc.prod ((convex_Icc (𝕜 := ℝ) b.lo b.hi).isPreconnected)
  have hh (p : ℝ × Space) (hp : p ∈ Q) : (h₀ : Filter.Germ (𝓝 p) ℝ).IsConstant := by
    obtain ⟨c,hc⟩ := (h.smooth _ hp.1 _ hp.2).valid.coordinate
    refine ⟨c,?_⟩
    exact (Box.event_cont.continuousAt.tendsto.eventually hc).mono
      fun y hy => sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hy)
  refine ⟨h₀ a,?_⟩
  intro t ht z hz
  obtain ⟨c,hc⟩ := (h.smooth t ht z hz).valid.coordinate
  have hc' : h₀ (t,z) = h₀ a := eq_of_germ_isConstant_on hh hQ ⟨ht,hz⟩ aQ
  have hc'' : h₀ (t,z) = c := by
    unfold h₀
    rw [hc.self_of_nhds]
    ring
  rwa [← hc',hc'']

theorem forward_after_graph {q : Chart} {z : Point} {c : ℝ}
    (h : ∀ᶠ w in 𝓝 z, q.e.ℓ (q.U w) = label w+c) :
    ∀ᶠ w in 𝓝 z, forward q.u q.e.ℓ c (q.graph w) = w := by
  filter_upwards [h] with w hw
  unfold forward
  change q.graph w + (q.e.ℓ (q.U w) - c - label (q.graph w)) • PressureRows.db = w
  rw [hw,add_sub_cancel_right,q.graph_label,Chart.graph,add_assoc,← add_smul,
    sub_add_sub_cancel,sub_self,zero_smul,add_zero]

theorem restart_inverse_agrees {q q' : Chart} {z : Point} {c : ℝ}
    (h : Smooth q z)
    (hg : ∀ᶠ w in 𝓝 z, q.e.ℓ (q.U w) = label w+c)
    (hu : q'.u =ᶠ[𝓝 (q.graph z)] q.u) (he : q'.e = q.e)
    (hi : q'.InverseAt c (q.graph z)) : q'.Φ =ᶠ[𝓝 z] q.Φ := by
  have hF : forward q'.u q'.e.ℓ c (q.graph z) = z := by
    unfold forward
    rw [he,hu.self_of_nhds]
    exact (forward_after_graph hg).self_of_nhds
  have hc : ContinuousAt q.Φ (forward q'.u q'.e.ℓ c (q.graph z)) := by
    rw [hF]
    exact h.graph.continuousAt
  have hb : q.Φ (forward q'.u q'.e.ℓ c (q.graph z)) = label (q.graph z) := by
    rw [hF,q.graph_label]
  have hcoord : ∀ᶠ w in 𝓝 (forward q'.u q'.e.ℓ c (q.graph z)),
      q'.e.ℓ (q'.u (w + (q.Φ w - label w) • PressureRows.db)) = label w+c := by
    rw [hF]
    filter_upwards [hg,hu.comp_tendsto h.valid.graph_smooth.continuousAt.tendsto]
      with w hw hsol
    change q'.u (q.graph w) = q.u (q.graph w) at hsol
    change q'.e.ℓ (q'.u (q.graph w)) = label w+c
    rwa [he,hsol]
  have hφ := (hi.unique hc hb hcoord).symm
  rwa [hF] at hφ

end MHDFourCusp.MHD.PressureWord
end
#print axioms MHDFourCusp.MHD.PressureWord.Strip.fixed_gauge
#print axioms MHDFourCusp.MHD.PressureWord.restart_inverse_agrees
