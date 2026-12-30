import MHDFourCusp.TiltedJointEntryStatic
import MHDFourCusp.TiltedJointEntryMatch
import MHDFourCusp.TiltedJointEntryCurrents
import MHDFourCusp.TiltedJointEntryLow

/-!
# Initial bounds for all clocks on one Cauchy entrance

The state, its high regularity and its quadratic low residual are read
from the same chart. The constants for the normalized words are fixed
independently of the energy order. No regularity at later times is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open PressureRows (Chart)
open PressureEnergy (Box event)
open CartesianEnergy (perturbedProblem)
open MHDFourCusp.Terminal (Reference fixedSelection)
open MHDFourCusp.Terminal.ClockVariation (Fits)
open MHDFourCusp.Terminal.EntranceCell (HighCell chart rangeSet MatchesFace SmallJetFace)
open MHDFourCusp.Terminal.EntranceCell.OrderChoice (Setup)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Measured)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero)
open Divergence (dt)
open scoped ContDiff

variable {p : Setup} {i : Family} {ε Y Z A W X L C r M H : ℝ} {N n q : ℕ}
  {U : PlaneRays.Profile} {τ a x : Family → ℝ}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 p.R U τ a x i} {B b : Box} {f : Chart}
  {G L₁ H₁ c Λ ν₀ Δ d : ℝ} {cut : ℝ → ℝ} {v : Slope}

/-- The inclusion of a whole ball (radius ε⁴) and the small coefficient
test are valid on the *parent* cell, even before the final width choice. -/
theorem incoming (p : Setup) (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {i : Family} {Y Z A W X L : ℝ} {n q : ℕ}
      {U : PlaneRays.Profile} {τ a x : Family → ℝ}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i} {B : Box} {f : Chart},
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      Fits ε (τ i) p.δ B → Measured B (chart u w p.ρ) w 13 L →
      MatchesFace B (chart u w p.ρ) B f →
      (∀ z ∈ Icc B.lo B.hi, let t := event B.start z
        SmallCoefficient.Low f t ε p.J ∧ dist (f.U t) MHD.rest ≤ r/2 ∧
        ‖(state f t).2.1.2‖ ≤ 1/2 ∧ (∀ j, PressureEnergy.axis (f.U t) j ≤ 7/4) ∧
        f.J t ≤ 1 ∧ Metric.closedBall (LowerMatrix.normalized ε (state f t)) (ε^4)
          ⊆ rangeSet (p.κ i) stateRadius) ∧
      (∀ y z : Cell B, y.val 0 = z.val 0 →
        |f.J (event B.start y) - f.J (event B.start z)| ≤ 1*ε^52) := by
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,static_threshold p hr,angular_small]
    with ε he st ang
  intro i Y Z A W X L n q U τ a x ξ u w B f cell fit low matched
  have hs := left_mem_Icc.mpr B.time
  have eqJ (z) (hz : z ∈ Icc B.lo B.hi) :
      f.J (event B.start z) = (chart u w p.ρ).J (event B.start z) :=
    congrArg (fun v : Q => v.2.1.1) (matched.state_germ z hz).eq_of_nhds
  constructor
  · intro z hz t
    have h := cell.points B.start hs z hz
    have cap := cell.clock.upper B.start hs z hz
    have eq := (matched.state_germ z hz).eq_of_nhds
    have eqU : f.U t = (chart u w p.ρ).U t := congrArg (fun v : Q => v.1) eq
    refine ⟨(SmallJetFace.of_box cell.jet |>.transfer matched) z hz,?_⟩
    have test := st i _ _ h.smooth.valid cap h.first (cell.jet _ hs z hz)
    change state f t = state (chart u w p.ρ) t at eq
    rw [eqU,eq]
    exact ⟨test.1,test.2.1,test.2.2.1,(eqJ z hz).trans_le cap,test.2.2.2⟩
  · intro y z eq
    have width (j : Fin 2) : B.hi j.succ - B.lo j.succ ≤ 2*Real.pi := by
      rw [fit.right,fit.left,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rw [eqJ _ y.property,eqJ _ z.property]
    exact (angular_oscillation he low (cell.strip.smooth _ hs) width y z eq).trans ang.1

/-- Read both kinds of clock words from the Cauchy cell. A matching
chart needs smoothness only on the entrance of the requested subcell. -/
theorem read_words (z : Angles) (he : ε ∈ Ioc 0 1) (hs : ε*d ≤ 1/12)
    (hv : ‖v‖ ≤ d) (hN : N ≤ n)
    (cell : HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
      Y Z p.J (p.O i) p.n₀ A W X B u w)
    (low : Measured B (chart u w p.ρ) w 13 L)
    (res : B.On (fun t => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state (chart u w p.ρ)) t).2.2‖ ≤ (C+1)*ε^2))
    (matched : MatchesFace B (chart u w p.ρ) B f)
    (row : f.e = (fixedSelection i).e.scaled ε)
    (plan : LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ)
    (prof : LowerMatrix.Profile cut (Δ*ε^2))
    (test : StripNorm.UniformTest (symbols (fixedSelection i).e) Top.form
      (rangeSet (p.κ i) stateRadius) M H)
    {y : PressureEnergy.Space} (hy : y ∈ Icc B.lo B.hi)
    (smooth : Smooth f (event B.start y))
    (slope : ‖(state f (event B.start y)).2.1.2‖ ≤ 1/2)
    (speed : ∀ j, PressureEnergy.axis (f.U (event B.start y)) j ≤ 7/4)
    (cap : f.J (event B.start y) ≤ 1)
    (ball : Metric.closedBall (LowerMatrix.normalized ε (state f (event B.start y))) (ε^4)
      ⊆ rangeSet (p.κ i) stateRadius) :
    let F := affineClock (Cartesian.time 2) (B.start • dt) (lowerLapse (torusProfile z d v) ε)
    (∀ α : Word, α.length ≤ 13 →
      ‖jet α (LowerMatrix.normalized ε ∘ state f ∘ F) (event 0 y)‖ ≤
        uniformClockCost 13 (max L (C+1))) ∧
    Input f F cut (ν₀/ε) N ε M H (uniformClockCost n A) (event 0 y) := by
  intro F
  have ht := left_mem_Icc.mpr B.time
  have hf : ContDiff ℝ ∞ F := by
    unfold F
    rw [affine_entrance]
    exact entranceClock_smooth _ _ (torusProfile_smooth _ _ _)
  have eq : F (event 0 y) = event B.start y := by
    unfold F
    rw [affine_entrance]
    exact entranceClock_zero _ _ _ _
  have hq : Smooth f (F (event 0 y)) := eq.symm ▸ smooth
  obtain ⟨l,h⟩ := matched_words z he hs hv row smooth (cell.strip.smooth _ ht y hy)
    (matched.state_germ y hy) (low.regular _ ht y hy) (res _ ht y hy)
    (cell.derivatives.regular _ ht y hy)
  refine ⟨l,⟨(fixedSelection i).e,_,row,test,?_⟩,
    hf.continuous.continuousAt.tendsto.eventually hq.valid_germ,
    hq.packed.comp _ hf.contDiffAt,eq.symm ▸ cap,?_,fun α hp hn => h α hp (hn.trans hN)⟩
  · rw [eq]
    exact ball (Metric.mem_closedBall_self (pow_nonneg he.1.le _))
  · dsimp only
    rw [eq]
    exact graph_multiplier he smooth.valid speed slope plan prof

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.incoming
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.read_words
