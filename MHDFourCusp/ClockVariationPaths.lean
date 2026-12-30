import MHDFourCusp.ClockVariationPlane

/-!
# Applying the spatial formula in each pressure chart

Differentiate at fixed label separately on each chart. For the new
chart this uses its actual smooth inverse. Only after differentiating
do we identify its graph point with the old physical point.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem value_eq {V W : State} {δ c m : ℝ} (hn : δ ≠ 0)
    (hv : row δ V - c = m) (hw : row δ W - c = m) : V p = W p := by
  apply mul_left_cancel₀ (inv_ne_zero hn)
  exact sub_left_inj.mp (hv.trans hw.symm)

theorem event_time (s l : ℝ) (y : Y 2) :
    HasDerivAt (fun a => event a l y) Divergence.dt s := by
  have hx := (((hasDerivAt_id' s).smul_const (e (n := 2) none)).add_const
    (l • db)).add_const (liftY y)
  rw [one_smul] at hx
  exact hx

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include g

theorem anchor (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    (actualChart u w ρ t).graph (event s l y) =
      w.base (s,oldLabel u w ρ s l y) y := by
  obtain ⟨hp,he,_⟩ := g.at_level hs hl y
  rw [← he]
  exact hp.center

theorem actual_law (he : 0 < ε)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let b := oldLabel u w ρ s l y
    let J := w.J (s,b)
    let z := w.base (s,b) y
    Law ε (Pressure.slope i) (jet ε J u.sol z) (tensor ε J u.sol z)
      (PressureRows.D Divergence.dt (actualChart u w ρ t).J (event s l y)) := by
  intro b J z
  let f := actualChart u w ρ t
  let path := fun v => f.graph (event v l y)
  have hz : path s = z := anchor g hs hl y
  have hv := g.points s (interior_subset hs) b (g.old (interior_subset hs) hl.le y).1.le y
  have hu : ContDiffAt ℝ 2 u.sol (path s) := by rw [hz]; exact hv.smooth.of_le (by decide)
  have heq : ∀ᶠ q in 𝓝 (path s), Divergence.SolvesAt u.sol q := by
    rw [hz]
    exact hv.equation
  have hΦ := (g.at_level hs hl y).2.2.1
  have ht := event_time s l y
  have hc : HasDerivAt path
      (Divergence.dt + PressureRows.D Divergence.dt f.Φ (event s l y) • db) s := by
    have hd := PressureRows.Chart.graph_D (g := f)
      (hΦ.differentiableAt (by simp)) Divergence.dt
    refine (hd.diff.hasFDerivAt.comp_hasDerivAt s ht).congr_deriv ?_
    exact hd.value.trans (by rw [PressureRows.label_t,sub_zero])
  have hj : ContDiffAt ℝ ∞ f.J (event s l y) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hJ := (hj.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ht
  rw [← hz]
  refine law hu heq he.ne' (slope_ne i) hv.spacing.ne' hc hJ ?_ ?_
  · filter_upwards [isOpen_interior.mem_nhds hs] with v hvs
    have val (a : ℝ) (ha : a ∈ interior (Times ε τ i)) :
        row (denom i ε) (u.sol (path a)) - w.origin = l := by
      rw [show path a = _ from anchor g ha hl y]
      exact (g.old (interior_subset ha) hl.le y).2.1
    exact value_eq w.ne (val v hvs) (val s hs)
  filter_upwards [isOpen_interior.mem_nhds hs] with v hvs
  have hu' : ContDiffAt ℝ ∞ u.sol (path v) := by
    rw [show path v = _ from anchor g hvs hl y]
    exact (g.points _ (interior_subset hvs) _ (g.old (interior_subset hvs) hl.le y).1.le y).smooth
  change f.J (event v l y) * grad u.sol (path v) 0 p = _
  rw [grad,Divergence.D_field (hu'.differentiableAt (by simp))]
  exact g.signed hvs hl y

include h in
theorem plane_law (hs : s ∈ interior (Times ε τ i)) (hb : |b| ≤ ρ) (y : Y 2) :
    let J := w.J (s,b)
    let z := w.base (s,b) y
    Law ε (Pressure.slope i) (jet ε J d.sol z) (tensor ε J d.sol z) (w.Jt (s,b)) := by
  have hy := g.box (interior_subset hs) hb
  have ht := g.incoming _ (interior_subset hs)
  obtain ⟨hd,heq⟩ := Reference.smooth_physical h.ready h.plane w hy ht.2 y
  have hΦ := (w.smooth_Φ.differentiableOn (by simp) _ hy).differentiableAt
    (prod_mem_nhds (Ioc_mem_nhds ht.1 ht.2) (isOpen_Ioo.mem_nhds hy.2))
  have hv : DifferentiableAt ℝ (fun a => w.Φ (a,b)) s :=
    hΦ.comp (f := fun a => (a,b)) s (differentiableAt_id.prodMk (differentiableAt_const b))
  have hc : HasDerivAt (fun a => w.base (a,b) y)
      (Divergence.dt + deriv (fun a => w.Φ (a,b)) s • db) s := by
    have hx := (((hasDerivAt_id' s).smul_const (e (n := 2) none)).add
      (hv.hasDerivAt.smul_const db)).add_const (liftY y)
    rw [one_smul] at hx
    exact hx
  have hJ : HasDerivAt (fun a => w.J (a,b)) (w.Jt (s,b)) s :=
    (w.J_time hy).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)
  refine law (path := fun v => w.base (v,b) y) (G := fun v => w.J (v,b))
    (s := s) (U := d.sol) (hd.of_le (by decide)) heq h.time.pos.ne' (slope_ne i)
    (w.J_pos hy ht.2).ne' hc hJ ?_ ?_
  · have val (v : ℝ) (hvs : v ∈ Times ε τ i) :
        row (denom i ε) (d.sol (w.base (v,b) y)) - w.origin = b := by
      have hn := w.normalization (g.box hvs hb)
      rw [map_sub] at hn
      rw [Window.base,(incoming_physical h.ready h.plane w (g.box hvs hb)
        (g.incoming _ hvs).2 y).2]
      exact hn
    filter_upwards [mem_interior_iff_mem_nhds.mp hs] with v hvs
    exact value_eq w.ne (val v hvs) (val s (interior_subset hs))
  filter_upwards [mem_interior_iff_mem_nhds.mp hs] with v hvs
  exact plane_pressure h g hvs hb y 0

end MHDFourCusp.Terminal.ClockVariation
end
