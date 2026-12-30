import MHDFourCusp.EntranceCellBound

/-!
# Smooth regular pressure coordinates on the full open strip

The equilibrium branch, rescaled by ε, admits an inverse with a
uniform normal gap. The inverse laws identify this local inverse with
the periodic position. In particular the Cartesian event belongs to
the given development and the magnetic field is divergence free there.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureRows (forward atJet)
open MHD.PressureWord (state pack)

variable {η M H : ℝ}

/-- The periodic field agrees with the development on a neighborhood
of each physical anchor. -/
structure AtPoint (q : ℕ) (ρ L κ M : ℝ)
    (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (z : Space 2) : Prop where
  inside : (chart u w ρ).graph z ∈ u.dom
  germ : physical u =ᶠ[𝓝 ((chart u w ρ).graph z)] u.sol
  magnetic : Divergence.divB (physical u) ((chart u w ρ).graph z) = 0
  pressure : row (denom i ε) ((chart u w ρ).U z) = PressureRows.label z + w.origin
  gap : (chart u w ρ).WithGap w.origin ((chart u w ρ).graph z) (fixedSelection i).δ
  smooth : PressureWord.Smooth (chart u w ρ) z
  close : dist ((chart u w ρ).args z) (rest,0) ≤ κ
  first : dist ((chart u w ρ).args z) (rest,0) ≤ firstCost i L ρ M * ε
  residual : 54 ≤ q →
    ‖(state (chart u w ρ) z).2.2‖ ≤ (L + residualCost i ρ M) * ε^3
  bound : 54 ≤ q → (chart u w ρ).J z ≤ 1 →
    ‖state (chart u w ρ) z‖ ≤ stateBound i ρ L κ M

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (ha : Reading i η M) (hr : Radius i κ H) (hc : Small i ε ρ L κ η M)

theorem graph_eq (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (g : EntranceStrip N q ρ u d w t) :
    (chart u w ρ).graph (event s l y) = w.base (s,oldLabel u w ρ s l y) y := by
  have he : (chart u w ρ).Φ (event s l y) = (actualChart u w ρ t).Φ (event s l y) :=
    (position_germ u w hs hl y).eq_of_nhds
  rw [← ClockVariation.anchor g hs hl y,PressureRows.Chart.graph,PressureRows.Chart.graph,he]

theorem spacing_germ (t : Selection i (w.ch.state (τ i,a i)) (denom i ε))
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    (chart u w ρ).J =ᶠ[𝓝 (event s l y)] (actualChart u w ρ t).J :=
  ((position_germ u w hs hl y).fderiv (𝕜 := ℝ)).mono fun _ hv => DFunLike.congr_fun hv db

include h g hg ha hr hc

theorem at_label (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    AtPoint q ρ L κ M u w (event s l y) ∧
      Comparison i q ε ρ L M (w.J (s,oldLabel u w ρ s l y))
        (state (chart u w ρ) (event s l y)) (planeState w (s,oldLabel u w ρ s l y)) := by
  let b := oldLabel u w ρ s l y
  let z := w.base (s,b) y
  let p := event s l y
  let f := chart u w ρ
  let e := (fixedSelection i).scaled h.time.pos.ne'
  have ht := interior_subset hs
  have hb : |b| < ρ := (g.old ht hl.le y).1
  have hy := g.box ht hb.le
  have hz : f.graph p = z := graph_eq hs hl y g
  have ht' := (h.inside h.time w ht g.size.2 hb.le y).1
  have hw := g.points s ht b hb.le y
  have hu : physical u =ᶠ[𝓝 z] u.sol := physical_germ u hw.inside ht'
  have hd : ContDiffAt ℝ ∞ (physical u) z := hw.smooth.congr_of_eventuallyEq hu
  obtain ⟨hv,hb'⟩ := compare_at h g hg ha hc ht hb.le y
  have hh : jetAt (physical u) z ∈ e.accepted := (jet_germ hu).symm ▸ hv
  obtain ⟨φ,hφ⟩ := e.section_exists w.origin (hd.of_le (by decide))
    (solves_germ hu hw.equation) hh
  obtain ⟨h₁,h₂,h₃,_⟩ := g.at_level hs hl y
  have he : e.e.ℓ = t.e.ℓ := (signed i h.time.pos).trans t.branch.signed.symm
  have hf : forward (physical u) e.e.ℓ w.origin z = p := by
    rw [forward,hu.eq_of_nhds,he]
    exact h₂
  have hi : φ =ᶠ[𝓝 p] actualPosition u w ρ := by
    rw [← hf]
    exact inverse_germ hφ.toPatch h₁.toPatch hu he
  have gap : f.WithGap w.origin z (fixedSelection i).δ :=
    hφ.transport (by rw [hf]; exact (position_germ u w hs hl y).trans hi.symm)
  have hf' : forward f.u f.e.ℓ w.origin z = p := hf
  have hv' : f.Valid p := hf' ▸ gap.valid
  have hd' : state f p = pack (atJet (branch i ε) (jetAt u.sol z)) := by
    rw [state,← hf',gap.data_eq]
    change pack (atJet (branch i ε) (jetAt (physical u) z)) = _
    rw [jet_germ hu]
  have hb'' : Comparison i q ε ρ L M (w.J (s,b)) (state f p) (planeState w (s,b)) :=
    by rw [hd']; exact hb'
  have hclose : dist (f.args p) (rest,0) ≤ κ := hb''.close.trans hc.close
  have hspec := hr.scaled h.time.pos hclose
  have hvv : ‖(planeState w (s,b)).2.2‖ ≤ L * ε^3 := by
    change ‖(w.V (s,b),(0:PressureRows.Bundle))‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (hg.all _ hy).residual
  have res (hq : 54 ≤ q) := hb''.residual_norm hq h.time.pos h.time.small ha.cost hg.cost
    (floor_bound h.time hg ht hb.le) hvv
  refine ⟨⟨?_,?_,?_,?_,?_,⟨hv',?_,?_,hspec.speed,hspec.vector⟩,
    hclose,hb''.close,fun hq => (res hq).1,fun hq hj =>
      packed_bound hclose hv'.positive hj (res hq).2⟩,hb''⟩
  · rw [graph_eq hs hl y g]; exact hw.inside
  · rw [graph_eq hs hl y g]; exact hu
  · rw [graph_eq hs hl y g,div_germ hu]; exact hw.magnetic
  · change row (denom i ε) (f.U p) = PressureRows.label p + _
    rw [← signed i h.time.pos,← hf']
    exact gap.coordinate.self_of_nhds
  · rw [graph_eq hs hl y g]; exact gap
  · rw [hz]; exact hd
  · exact h₃.congr_of_eventuallyEq (position_germ u w hs hl y)

end MHDFourCusp.Terminal.EntranceCell
end
