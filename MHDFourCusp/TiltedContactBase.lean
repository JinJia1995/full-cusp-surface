import MHDFourCusp.TiltedContactPlacement
import MHDFourCusp.TiltedContactFace
import MHDFourCusp.TiltedRestart27Four

/-!
# Clearance of the old graph and the four flat regions

The lower bound is global in the longitudinal coordinate. Its use here
only justifies lowering the old graph. It does not give the first
horizontal lifespan.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullAtlas Set Filter Topology MHD MHD.Pressure Regional
open FullBoundary (Development)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open MHD.PressureRows (Selection label)
open MHD.PressureWord.Top.Joint.Fiber (atLabel Source Budget CenteredPencil)
open scoped ContDiff

namespace OrderChoice.Setup

theorem roof_floor (p : Setup) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)},
      p.cell N q ε F p₀ P T U τ a x d → ∀ y, 2*ε^50 < T y := by
  have small : ∀ᶠ e : ℝ in 𝓝 0, 2*e^50*e < Family.rightFast.τ/2 :=
    (show ContinuousAt (fun e : ℝ => 2*e^50*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos Family.rightFast.τ_pos)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with ε less
  intro N q F p₀ P T U τ a x d cell y
  obtain ⟨w,R,θ,S,_,base,_,eq,stage⟩ := cell.ready.formation.geometry
  have g : Plateaus ε 1 w R T θ τ S := ⟨eq,stage⟩
  have bound := (base.1.bounds y).1.trans ((g.stage Family.rightFast).lower y)
  exact ((lt_div_iff₀ cell.time.pos).mpr less).trans_le
    (bound.trans (g.le Family.rightFast y))

theorem roof_old {ε : ℝ} {N q : ℕ} {F : ℝ} {p₀ : ℕ}
    {T : ℝ → ℝ} {U : PlaneRays.Profile}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    (arr : Arrival N q F p₀ T U u) (x : ℝ) (y : Y 2) (t : ℝ)
    (ht : 0 ≤ t) (lt : t < T x-ε^50/2) : FullAtlas.event t x y ∈ u.dom := by
  apply arr.inside
  change 0 ≤ Cartesian.time 2 (FullAtlas.event t x y) ∧
    Cartesian.time 2 (FullAtlas.event t x y) <
      T (Cartesian.longitudinal 2 (FullAtlas.event t x y))-ε^50/2
  simpa only [FullAtlas.time_event,FullAtlas.long_event] using And.intro ht lt

theorem placed_plateau (p : Setup) (i : Family) (v : Budget) (M W : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {l b : Strip.Point 2} {κ c k A : ℝ} {S : FullCover.Angles → ℝ}
      {Y : FullCover.Angles → Divergence.Point}
      (_z : CenteredPencil u (chart u w p.ρ) (τ i-ε^50) i ε κ v l b S Y),
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Source u (chart u w p.ρ) (τ i-ε^50) ε c k A l b →
      (∀ y : Icc l b, dist ((chart u w p.ρ).args (atLabel (τ i-ε^50) y)) (MHD.rest,0) ≤ M*ε) →
      ∀ X θ, |X-PressureRows.label (Y θ)| < W*ε^6 → T X = τ i := by
  filter_upwards [p.plane_plateau i (W+1),p.placement i v M,Ioo_mem_nhdsGT zero_lt_one]
    with ε flat near he
  intro N q F p₀ P T U τ a x d ξ u w t l b κ c k A S Y z h g hg src init X θ hit
  apply flat h g hg
  apply (abs_sub_le X (PressureRows.label (Y θ)) (x i)).trans
  rw [add_mul,one_mul]
  exact add_le_add hit.le ((near z h g hg src init θ).trans
    (pow_le_pow_of_le_one he.1.le he.2.le (by decide)))

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.placed_plateau
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.roof_floor
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.roof_old
