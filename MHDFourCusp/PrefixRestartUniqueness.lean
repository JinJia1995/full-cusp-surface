import MHDFourCusp.PrefixPressureGauge
import MHDFourCusp.CollarChartPullback

/-! Two pressure graphs that meet and have the same physical germ
and gauge agree as germs there. This permits overlap comparisons
for successive restarts without prescribing a global chart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart label)
open PressureEnergy (event Space)
open scoped ContDiff Topology

theorem pressure_germ_unique {q q' : Chart} {z : Point} {c : ℝ}
    (h : Smooth q z) (h' : Smooth q' z)
    (hg : ∀ᶠ w in 𝓝 z, q.e.ℓ (q.U w) = label w+c)
    (hg' : ∀ᶠ w in 𝓝 z, q'.e.ℓ (q'.U w) = label w+c)
    (hx : q.graph z = q'.graph z) (he : q.e = q'.e)
    (hu : q.u =ᶠ[𝓝 (q.graph z)] q'.u) : q.Φ =ᶠ[𝓝 z] q'.Φ := by
  have hb : PressureRows.pressureX q.e.ℓ (PressureRows.jetAt q.u (q.graph z)) ≠ 0 := by
    change q.normalLabel (q.graph z) ≠ 0
    rw [q.normalLabel_inv h.valid]
    exact inv_ne_zero h.valid.positive.ne'
  obtain ⟨φ,hi,_⟩ := Chart.inverse_of_smooth (n := ∞) q.e c (by decide) h.physical hb
  let k : Chart := ⟨q.u,φ,q.e⟩
  have h₁ : k.Φ =ᶠ[𝓝 z] q.Φ := restart_inverse_agrees h hg (EventuallyEq.rfl) rfl hi
  have hi' : k.InverseAt c (q'.graph z) := hx ▸ hi
  have hu' : k.u =ᶠ[𝓝 (q'.graph z)] q'.u := by
    rw [← hx]
    exact hu
  have h₂ := restart_inverse_agrees h' hg' hu' (show k.e = q'.e from he) hi'
  exact h₁.symm.trans h₂

/-- Continue equality along a time segment on a fixed pressure label.
At a meeting point the two physical germs must agree, as they do for
two representatives of the same greatest development. -/
theorem pressure_trace_germ_unique {q q' : Chart} {a b c : ℝ} {z : Space}
    (hab : a ≤ b) (he : q.e = q'.e)
    (h : ∀ t ∈ Icc a b, Smooth q (event t z))
    (h' : ∀ t ∈ Icc a b, Smooth q' (event t z))
    (hg : ∀ t ∈ Icc a b, ∀ᶠ w in 𝓝 (event t z), q.e.ℓ (q.U w) = label w+c)
    (hg' : ∀ t ∈ Icc a b, ∀ᶠ w in 𝓝 (event t z), q'.e.ℓ (q'.U w) = label w+c)
    (hMeet : ∀ t ∈ Icc a b, q.graph (event t z) = q'.graph (event t z) →
      q.u =ᶠ[𝓝 (q.graph (event t z))] q'.u)
    (h₀ : q.Φ (event a z) = q'.Φ (event a z)) :
    ∀ t ∈ Icc a b, q.Φ =ᶠ[𝓝 (event t z)] q'.Φ := by
  let I := Icc a b
  let p : ℝ → Point := fun t => event t z
  let E : Set I := {t | q.Φ (p t) = q'.Φ (p t)}
  have pcont : Continuous p :=
    PressureEnergy.Box.event_cont.comp (continuous_id.prodMk continuous_const)
  have get (t : I) (ht : t ∈ E) : q.Φ =ᶠ[𝓝 (p t)] q'.Φ := by
    have hpos : q.graph (p t) = q'.graph (p t) := by
      change q.Φ (p t) = q'.Φ (p t) at ht
      simp only [Chart.graph,ht]
    exact pressure_germ_unique (h _ t.2) (h' _ t.2) (hg _ t.2) (hg' _ t.2)
      hpos he (hMeet _ t.2 hpos)
  have hopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    exact (get t ht).comp_tendsto ((pcont.comp continuous_subtype_val).continuousAt.tendsto)
  have close (f : Chart) (hs : ∀ t ∈ Icc a b, Smooth f (event t z)) :
      Continuous (fun t : I => f.Φ (p t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hh : ContinuousAt f.Φ (p t) := (hs _ t.2).graph.continuousAt
    have ht : Tendsto (fun s : I => p s) (𝓝 t) (𝓝 (p t)) :=
      (pcont.comp continuous_subtype_val).continuousAt
    exact hh.tendsto.comp ht
  have hclosed : IsClosed E := isClosed_eq (close q h) (close q' h')
  haveI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hall : E = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩
    ⟨⟨a,left_mem_Icc.mpr hab⟩,h₀⟩
  intro t ht
  exact get ⟨t,ht⟩ (by rw [hall]; trivial)

end MHDFourCusp.MHD.PressureWord
end
#print axioms MHDFourCusp.MHD.PressureWord.pressure_germ_unique
#print axioms MHDFourCusp.MHD.PressureWord.pressure_trace_germ_unique
