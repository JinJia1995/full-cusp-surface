import MHDFourCusp.TiltedCollarProjection
import MHDFourCusp.TiltedCollarFixed
import MHDFourCusp.HighCauchy
import MHDFourCusp.LowerMatrixEntrance
import MHDFourCusp.CylinderBounds

/-!
# The periodic Cauchy entrance supplies all inputs of the disk construction

The center estimates use the physical state, its slope and its residual.
The high spatial derivatives used in the local existence theorem are obtained
by restricting the very same spacetime pressure chart. The constants here
are independent of the choice of Cauchy perturbation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Chart Selection Axis dy)
open MHD.CartesianEnergy (perturbedProblem Ball Arrival mem_cell)
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (atLabel)
open MHD.PressureWord.Top.Joint.Fiber.CollarInverse (ChartSample)
open ClockVariation
local notation "Y₂" => Strip.Point 2

variable {ε D r R ρ L F ζ δ κ η ξ₀ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {n n₀ m : ℕ} {B : Box} {A M K H V G Y Z J Λ W X : ℝ}

/-- A smaller common state ball is allowed, e.g. for a later graph restart. -/
theorem physical_system (ball : Ball ξ₀) (hη : η ≤ ξ₀)
    (great : Greatest u) :
    Collar.Physical u (physical u) η := by
  refine ⟨great,rfl,rfl,rfl,fun _ => rfl,?_,fun _ hp => on_domain u hp⟩
  intro v hv
  exact ball.speed ε ξ v (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hv).le.trans hη))

theorem ball_safe (ball : Ball ξ₀) (hη : η ≤ ξ₀) : Metric.ball rest η ⊆ MHD.Ω :=
  fun _ hv => (ball.oblique
    (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hv).le.trans hη))).1

def sideCost (i : Family) (L ρ M : ℝ) :=
  max 1 (max (firstCost i L ρ M) (L + residualCost i ρ M))

theorem sideCost_nonneg (i : Family) (L ρ M : ℝ) : 0 ≤ sideCost i L ρ M :=
  zero_le_one.trans (le_max_left _ _)

theorem AtPoint.entry_size {z : Point} (pt : AtPoint q ρ L κ M u w z)
    (he : ε ∈ Ioc (0:ℝ) 1) (hq : 54 ≤ q)
    (cap : (chart u w ρ).J z ≤ 1) {B₁ : ℝ} (fee : sideCost i L ρ M ≤ B₁) :
    Collar.EntrySize (chart u w ρ) z B₁ ε := by
  have first := pt.first.trans (mul_le_mul_of_nonneg_right
    (((le_max_left _ _).trans (le_max_right _ _)).trans fee) he.1.le)
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_zero_right] at first
  have bound : L + residualCost i ρ M ≤ B₁ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans fee
  have pay := (sideCost_nonneg i L ρ M).trans fee
  refine ⟨cap,first.1,first.2,(pt.residual hq).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right bound (pow_nonneg he.1.le 3)).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.1.le he.2 (by decide)) pay)

theorem HighCell.collar_inputs
    (cell : HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 54 ≤ q) (hw : δ ≤ ρ/4) (fit : Fits ε (τ i) δ B) (hm : m ≤ n)
    (ball : Ball ξ₀) (hη : η ≤ ξ₀) (great : Greatest u) :
    let f := chart u w ρ
    0 < B.start ∧ Collar.Physical u f.u η ∧
    Collar.DataAt f B.start δ (lower i) (4^m*A) (sideCost i L ρ M) ε m ∧
    Collar.Incoming f B.start δ u.dom := by
  have sys : Collar.Physical u (chart u w ρ).u η := physical_system ball hη great
  have hs : 0 < B.start := by
    rw [fit.start]
    exact (by norm_num : (0:ℝ) < 73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset (h.time.last i))).1.1.le)
  refine ⟨hs,sys,?_⟩
  have perΦ (j : Axis) : Function.Periodic (chart u w ρ).Φ ((2*Real.pi) • dy j) :=
    position_periodic g j
  have perU (j : Axis) : Function.Periodic (chart u w ρ).u ((2*Real.pi) • dy j) :=
    physical_periodic u j
  refine sys.entrance (zero_le_one.trans cell.derivatives.large) perΦ perU ?_
  intro z hz hy
  have mem : z ∈ Icc B.lo B.hi := by
    rw [fit.left,fit.right]
    exact mem_cell.mpr ⟨hz.le,hy⟩
  have start := left_mem_Icc.mpr B.time
  have pt := cell.points B.start start z mem
  have size := pt.entry_size ⟨h.time.pos,h.time.small⟩ hq (cell.clock.upper _ start z mem) le_rfl
  have full := cell.derivatives.regular B.start start z mem
  exact ⟨pt.inside,pt.smooth,label_face h g hg hw fit z mem,size.state,
    fun α hα => full.packed α (hα.trans hm),
    fun α hα => full.position α (by omega)⟩

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.physical_system
#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.collar_inputs
