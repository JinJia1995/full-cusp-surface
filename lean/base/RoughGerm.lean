import RoughWave
import RoughOperator
import RawGerm

/-!
# The transverse evolution and slope equations on a neighborhood

The rough test needs the W evolution equation in place of compatibility.
We keep the V slot zero to use the same scalar output functionals for
both tests. The slope equation is unchanged.
-/

namespace Cusp.StripNorm.Frozen
open Filter Frame Normal Column FromGraph
open scoped ContDiff Topology
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

def roughForcing (b : Symbols ι E) (z : Q ι E) : Output ι E :=
  (0, waveForcing b z, (forcing b z).2.2)

theorem roughForcing_smooth {z : Q ι E} (hb : b.RegularAt z) :
    ContDiffAt ℝ ∞ (roughForcing b) z := by
  unfold roughForcing
  exact ContDiffAt.prodMk contDiffAt_const ((wave_smooth hb).prodMk (forcing_smooth hb).snd.snd)

theorem rough_at_solution (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    roughForcing b (q x) = roughPrincipal b t a y (site e q x) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      exact wave_eq h i
    · funext i
      exact slope_eq h i

/-- Only the chart, regularity and spectral identity enter the equations.
The zero form lets us apply the pointwise theorem at each nearby point. -/
theorem rough_solution_germ (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z)) :
    ∀ᶠ z in 𝓝 x, roughForcing b (q z) = roughPrincipal b t a y (site e q z) := by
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
  exact rough_at_solution h0

theorem roughForcing_plane (b : Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    roughForcing b z = 0 := by
  refine Prod.ext rfl (Prod.ext (wave_plane b hz) ?_)
  have hk := congrArg (fun u : Output ι E => u.2.2) (forcing_plane b hz)
  exact hk

/-- Only derivatives of V, W and K occur in these two rows. -/
theorem roughPrincipal_plane (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (w : Site κ ι E) (hh : ∀ i, H ι E (w.2 i) = 0)
    (hk : ∀ i, (G ι E (w.2 i)).2 = 0) :
    roughPrincipal b t a y w = 0 := by
  have hH (i : κ) : (w.2 i).2.2 = 0 := hh i
  have hK (i : κ) : (w.2 i).2.1.2 = 0 := hk i
  simp [roughPrincipal, rowError, Coeff.D₀, Coeff.along, Coeff.s, slopes, column, hH, hK]
  exact ⟨rfl, rfl⟩

theorem rough_reference_germ (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    ∀ᶠ z in 𝓝 x, roughForcing b (r z) = roughPrincipal b t a y (site e r z) := by
  let K := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E)
  filter_upwards [h.chart.plane.eventually_nhds] with z hp
  have hh (i : κ) : H ι E ((site e r z).2 i) = 0 :=
    (ChartData.projection_zero e i h.ref (H ι E) (hp.mono fun _ hz => hz.1)).self_of_nhds
  have hk (i : κ) : (G ι E ((site e r z).2 i)).2 = 0 :=
    (ChartData.projection_zero e i h.ref K (hp.mono fun _ hz => hz.2)).self_of_nhds
  exact (roughForcing_plane b hp.self_of_nhds.1).trans
    (roughPrincipal_plane b t a y (site e r z) hh hk).symm

end
end Cusp.StripNorm.Frozen
