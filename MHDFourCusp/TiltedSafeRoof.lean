import MHDFourCusp.TiltedContactRoof
import MHDFourCusp.TiltedSafeFace
import MHDFourCusp.TiltedSafeColumn

/-!
# A spacelike roof with its actual state range and magnetic constraint

Use a common core in each contact band. The spacelike lower bound
therefore applies to the actual field everywhere under this roof.
All four graphs, labels and solutions are kept fixed in this step.
-/
set_option autoImplicit false
set_option maxHeartbeats 8400000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem Arrival)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget
  FourGraphs absoluteTime absolutePosition coreWidth coreWidth_pos)
open Cauchy (contacts Admissible under face)
open Cauchy.CuspRoof (roof lift)
open scoped ContDiff

def safeWidth (v : Family → Budget) (i : Family) : ℝ :=
  coreWidth i ((timingData i).curvature/4) (v i).Δ

theorem safeWidth_pos (v : Family → Budget) (i : Family) : 0 < safeWidth v i :=
  coreWidth_pos i (div_pos (timingData i).curvature_pos (by norm_num)) (v i).hΔ

theorem supported_safe (p : Setup) (v : Family → Budget) {κ : ℝ} (hκ : 0 < κ)
    (L : Family → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i)
      {S : Family → Angles → ℝ} {Y : Family → Angles → Divergence.Point},
      p.cell N q ε F p₀ P T U τ a x d → Arrival N q F p₀ T U u →
      1 ≤ q → (∀ z, Divergence.datumDiv ξ z = 0) →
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
      let width := fun i => safeWidth v i*ε^6
      let R := roof T (ε^50) width S place
      Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts time place ∧
      face R \ u.dom = contacts time place ∧ (∀ i y, R (place i y) y = time i y) ∧
      (∀ z ∈ under R, u.sol z ∈ oblique ∧ MaterialPath.physicalDiv u z = 0 ∧
        (0 < Cartesian.time 2 z → ContDiffAt ℝ ∞ u.sol z ∧ Divergence.SolvesAt u.sol z ∧
          Divergence.divB u.sol z = 0) ∧
        ∀ v : State, 1/128*‖v‖^2 ≤ metric (u.sol z) v v -
          ∑ j : Fin 3, fderiv ℝ (Cauchy.top R) z (Divergence.dx j) *
            metric (u.sol z) (symbol j (u.sol z) v) v) := by
  obtain ⟨c,ball⟩ := CartesianEnergy.exists_ball
  obtain ⟨r,hr,ho,space⟩ := Cauchy.spacelike_ball
  let η := min c r
  have hη : 0 < η := lt_min ball.pos hr
  have hk (i : Family) : 0 < (timingData i).curvature/4 :=
    div_pos (timingData i).curvature_pos (by norm_num)
  let M := fun i => firstCost i p.L p.ρ (p.M i)
  filter_upwards [CartesianEnergy.safe_early p.radius hη hN,p.roof_floor,p.measured_entrance L,
    eventually_all.mpr (fun i => p.placed_plateau i (v i) (M i) (safeWidth v i)),
    eventually_all.mpr (fun i => (v i).safe_column i (hk i) hκ (M i) hη)]
    with ε early floor get flat band
  intro q F p₀ P T U τ a x d ξ u w S Y cell arr hq zero strips B f high low supports g time place width R
  obtain ⟨_,start,_,src⟩ := get u w cell high low
  have hh := pow_pos cell.time.pos 50
  have wide (i) : 0 < width i := mul_pos (safeWidth_pos v i) (pow_pos cell.time.pos 6)
  have part (i : Family) :
      ContDiff ℝ 10 (S i) ∧ ContDiff ℝ 10 (place i) ∧
      (∀ j y, place i (turn j y) = place i y) ∧
      (∀ p q, Cauchy.top (lift (ε^50) (width i) (S i) (place i)) p -
        Cauchy.top (lift (ε^50) (width i) (S i) (place i)) q ≤ 1/64*dist p q) ∧
      (∀ x y, |x-place i y| < width i → ∀ t ∈ Ico 0 (time i y), FullAtlas.event t x y ∈ u.dom) ∧
      (∀ x y, |x-place i y| < width i → T x = τ i) ∧
      (∀ y, 0 < S i y) ∧ (∀ j y, S i (turn j y) = S i y) ∧
      (∀ x y, |x-place i y| < width i → ∀ t, τ i-ε^50 < t → t < τ i-ε^50+S i y →
        u.sol (FullAtlas.event t x y) ∈ Metric.closedBall MHD.rest η ∧
        ContDiffAt ℝ ∞ u.sol (FullAtlas.event t x y)) := by
    obtain ⟨l,b,r,hr,sub,left,right,lo,up,⟨h⟩⟩ := supports i
    obtain ⟨gap,t,strip⟩ := strips i
    obtain ⟨n,I,Z,A,W,X,c⟩ := high i
    obtain ⟨s,e,min,max,graph⟩ := g.graphs i
    have localSource := (src i).restrict sub
    have init (y : Icc l b) :
        dist ((f i).args (atLabel (B i).start y)) (MHD.rest,0) ≤ M i*ε :=
      (c.points _ (left_mem_Icc.mpr (B i).time) _ (sub y.property)).first
    obtain ⟨_,st,sx,per,slope,cols,safe⟩ :=
      band i h (start i) hr left right lo up localSource rfl init min max graph
    exact ⟨st.of_le (by decide),sx,per,slope,cols,
      flat i h cell strip gap localSource init,fun y => min.trans_le (graph.bounds y).1,
      fun j y => graph.periodic j y,safe⟩
  have base := floor cell
  have pos := fun i => (part i).2.2.2.2.2.2.1
  have perS := fun i => (part i).2.2.2.2.2.2.2.1
  have perX := fun i => (part i).2.2.1
  have slopes := fun i => (part i).2.2.2.1
  have incl := fun i => (part i).2.2.2.2.1
  have near := fun i => (part i).2.2.2.2.2.1
  have sT : ContDiff ℝ 10 T :=
    cell.ready.tops.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have inj := cell.ready.formation.endpoints.separation.time.injective
  have adm : Admissible R := Cauchy.CuspRoof.admissible hh base cell.ready.tops.slope
    pos perS perX slopes
  obtain ⟨inside,edge,missing,center⟩ := Cauchy.CuspRoof.exact_face hh base pos wide near
    inj (roof_old arr) incl (g.boundary_points (fun _ => rfl))
  have regular := Cauchy.CuspRoof.below_values cell.time.pos pos wide near inj arr
    (early cell.ready hq arr) (fun i => (part i).2.2.2.2.2.2.2.2)
  have safe {z} (hz : z ∈ under R) : u.sol z ∈ Metric.closedBall MHD.rest c :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) (regular z hz).1
  have div := CartesianEnergy.constraint_under ball adm inside (fun _ h => safe h)
    (fun z hz ht => ((regular z hz).2 ht).of_le (WithTop.coe_le_coe.mpr le_top)) zero
  refine ⟨adm,Cauchy.CuspRoof.smooth sT (fun i => (part i).1) (fun i => (part i).2.1),
    inside,edge,missing,center,?_⟩
  intro z hz
  have small := Metric.closedBall_subset_closedBall (min_le_right c r) (regular z hz).1
  refine ⟨ho small,div z hz,?_,space R adm z _ small⟩
  intro ht
  exact ⟨(regular z hz).2 ht,
    (MaterialPath.solves_near u (Subset.refl Ω) (inside hz) ht).self_of_nhds,
    (MaterialPath.physicalDiv_eq u (inside hz) ht).symm.trans (div z hz)⟩

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.supported_safe
