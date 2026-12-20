import FrozenIdentity

/-!
# The raw equations on a neighborhood

Commuting the equations requires equality on a neighborhood. The physical
chart supplies the equations there, while the plane reference has vanishing
state and slope fields. Its spacing and physical value may vary.
-/

namespace Cusp.StripNorm.Frozen
open Filter Frame Normal Column Chain FromGraph
open scoped ContDiff Topology

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- All the physical chart identities are local at each nearby point. -/
theorem chart_germ (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    ∀ᶠ z in 𝓝 x, ChartData e t a y b q r φ l U A U₀ z := by
  have hk : ContinuousAt (fun z => Symbols.uk (q z)) x :=
    h.graph.continuous.continuousAt.fst.prodMk h.graph.continuous.continuousAt.snd.fst.snd
  have hmap := (graphMap_deriv e a l
    ((contDiff_infty_iff_fderiv.mp h.position).1 x)).continuousAt
  have hy : ∀ᶠ z in 𝓝 x, ∀ i, mixed e [y i] (fun w => (q w).1) z = (q z).2.2.2 i :=
    eventually_all.mpr h.chart.state_y
  have hφ : ∀ᶠ z in 𝓝 x, ∀ i, mixed e [y i] φ z = (q z).2.1.2 i :=
    eventually_all.mpr h.chart.phi_y
  have hsp := eventually_all.mpr h.chart.spacing
  have p := h.chart.physical
  filter_upwards [p.pull.eventuallyEq_nhds, hmap.eventually p.solution.eventually_nhds,
    hk.eventually p.matrix.eventually_nhds, h.chart.label.eventually_nhds,
    hk.eventually h.chart.normalized.eventually_nhds, h.chart.kernel.eventually_nhds,
    h.chart.state_a.eventuallyEq_nhds, hy.eventually_nhds, h.chart.phi_a.eventuallyEq_nhds,
    hφ.eventually_nhds, h.chart.plane.eventually_nhds, hsp.eventually_nhds]
    with z hp hs hm hl hn hR ha hw hj hK h0 hJ
  exact ⟨⟨p.time, p.label, p.transverse, hp, hs, hm⟩, hl, hn, hR, ha,
    fun i => hw.mono fun _ hv => hv i, hj, fun i => hK.mono fun _ hv => hv i, h0,
    fun i => hJ.mono fun _ hv => hv i⟩

/-- The raw equation is independent of the energy metric. The zero form
lets us apply the pointwise equation without assuming a nearby metric. -/
theorem solution_germ (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z)) :
    ∀ᶠ z in 𝓝 x, residual b t a y (site e q z) = 0 := by
  have hk : ContinuousAt (fun z => Symbols.uk (q z)) x :=
    h.graph.continuous.continuousAt.fst.prodMk h.graph.continuous.continuousAt.snd.fst.snd
  have hj : ∀ᶠ z in 𝓝 x, 0 < (q z).2.1.1 :=
    (isOpen_lt continuous_const h.graph.continuous.snd.fst.fst).mem_nhds h.positive
  filter_upwards [chart_germ h, hs, hj, hk.eventually h.kernel.eventually_nhds]
    with z hc hz hp hn
  have h0 : AtPoint e t a y b q r φ l U A U₀ (fun _ => 0) z :=
    ⟨hc, h.graph, h.ref, h.position, hz, hp, hn,
      differentiableAt_const (𝕜 := ℝ) (x := q z) (0 : LocalEnergy.Form E),
      fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact at_solution h0

theorem forcing_plane (b : Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    forcing b z = 0 := by
  have hv : (b.coeff z).V = 0 := congrArg Prod.fst hz
  have hw : (b.model z).W = 0 := congrArg Prod.snd hz
  simp [forcing, sourceV, sigmaU, hv, hw]
  exact ⟨rfl, rfl⟩

/-- In the compatibility row the only derivative of the spacing is
multiplied by V, so no restriction on that derivative is needed here. -/
theorem principal_plane (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (w : Site κ ι E) (hz : H ι E w.1 = 0)
    (hh : ∀ i, H ι E (w.2 i) = 0) (hk : ∀ i, (G ι E (w.2 i)).2 = 0) :
    principal b t a y w = 0 := by
  have hv : (b.coeff w.1).V = 0 := congrArg Prod.fst hz
  have hH (i : κ) : (w.2 i).2.2 = 0 := hh i
  have hK (i : κ) : (w.2 i).2.1.2 = 0 := hk i
  simp [principal, rowError, Coeff.D₀, Coeff.along, Coeff.s, slopes, column, hH, hK, hv]
  exact ⟨rfl, rfl⟩

theorem reference_germ (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    ∀ᶠ z in 𝓝 x, residual b t a y (site e r z) = 0 := by
  let K := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E)
  filter_upwards [h.chart.plane.eventually_nhds] with z hp
  have hh (i : κ) : H ι E ((site e r z).2 i) = 0 :=
    (ChartData.projection_zero e i h.ref (H ι E) (hp.mono fun _ hz => hz.1)).self_of_nhds
  have hk (i : κ) : (G ι E ((site e r z).2 i)).2 = 0 :=
    (ChartData.projection_zero e i h.ref K (hp.mono fun _ hz => hz.2)).self_of_nhds
  have hz : H ι E (site e r z).1 = 0 := hp.self_of_nhds.1
  rw [residual, forcing_plane b hz, principal_plane b t a y (site e r z) hz hh hk, sub_zero]

end Cusp.StripNorm.Frozen
