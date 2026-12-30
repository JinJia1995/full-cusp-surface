import MHDFourCusp.FirstSlice
import MHDFourCusp.TiltedContactRoof
import MHDFourCusp.TiltedMovingFour

/-!
# First slice for the same supported graphs used by the spacelike roof

Only the extra accuracy exponent for the horizontal reference is selected
here. Its maximum with the entrance exponent is taken before ε and ξ.
-/
set_option autoImplicit false
set_option maxHeartbeats 8400000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development Greatest)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem SmallData)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget
  FourGraphs absoluteTime absolutePosition columnWidth columnWidth_pos)
open Cauchy (Joined)
open Family
open scoped ContDiff


theorem supported_first (p : Setup) (v : Family → Budget) (κ : ℝ)
    (L : Family → ℝ) {N : ℕ} (hN : 21 ≤ N) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i)
      {S : Family → Angles → ℝ} {Y : Family → Angles → Divergence.Point},
      p.cell N q ε F p₀ P T U τ a x d → Greatest u →
      (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N Q ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
        ∃ t : Selection i ((w i).ch.state (τ i,a i)) (denom i ε),
          EntranceStrip N q p.ρ u d (w i) t) →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n I Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          I Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, ∃ l b : Strip.Point 2, ∃ r > (0:ℝ), Icc l b ⊆ Icc (B i).lo (B i).hi ∧
        l 0 = -r ∧ b 0 = r ∧ (∀ j : Fin 2, l j.succ = 0) ∧
        (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
        Nonempty (CenteredPencil u (f i) (B i).start i ε (ε*κ) (v i) l b (S i) (Y i))) →
      FourGraphs u f (fun i => (B i).start) ε κ S Y →
      let time := absoluteTime (fun i => (B i).start) S
      let place := absolutePosition Y
      ∃ t > (0:ℝ), Joined.Minimum time t ∧
        (∀ i y, t = time i y → i = rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ z, 0 ≤ Cartesian.time 2 z → Cartesian.time 2 z < b → z ∈ u.dom} t ∧
        ∀ x y, (FullAtlas.event t x y ∉ u.dom ↔ ∃ i, t = time i y ∧ x = place i y) ∧
          (FullAtlas.event t x y ∉ u.dom ↔ t = time rightFast y ∧ x = place rightFast y) := by
  let i := rightFast
  let M := firstCost i p.L p.ρ (p.M i)
  have hk : 0 < (timingData i).curvature/4 :=
    div_pos (timingData i).curvature_pos (by norm_num)
  obtain ⟨Q,pos,horiz⟩ := (v i).first_slice hk M hN p.radius
  refine ⟨Q,pos,?_⟩
  filter_upwards [horiz,p.measured_entrance L,p.placement i (v i) M,p.supported_timing v]
    with ε through get shift timing
  intro q F p₀ P T U τ a x d ξ u w S Y cell hu smooth small div strips B f high low supports g
  obtain ⟨_,start,_,src⟩ := get u w cell high low
  have cont := ((timing u w cell strips high low supports).2 i).2.1.continuous
  obtain ⟨l,b,r,hr,sub,left,right,lo,up,⟨h⟩⟩ := supports i
  obtain ⟨gap,t,strip⟩ := strips i
  obtain ⟨n,I,Z,A,W,X,c⟩ := high i
  have localSource := (src i).restrict sub
  have init (y : Icc l b) :
      dist ((f i).args (atLabel (B i).start y)) (MHD.rest,0) ≤ M*ε :=
    (c.points _ (left_mem_Icc.mpr (B i).time) _ (sub y.property)).first
  exact through cell.ready ξ smooth small div hu start g h hr left right lo up localSource rfl init cont
    (shift h cell strip gap localSource init)

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.supported_first
