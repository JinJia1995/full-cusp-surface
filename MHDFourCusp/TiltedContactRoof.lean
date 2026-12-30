import MHDFourCusp.TiltedContactBase
import MHDFourCusp.TiltedContactBand

/-!
# The common upper graph in the actual perturbed development

Use the four supported contact charts of a single arrival. The roof
is specified explicitly, including away from the lifted bands.
All radii are chosen before the physical datum and the amplitude.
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
  FourGraphs absoluteTime absolutePosition columnWidth columnWidth_pos)
open Cauchy (contacts Admissible under face)
open Cauchy.CuspRoof (roof lift)
open scoped ContDiff

def bandWidth (v : Family → Budget) (i : Family) : ℝ :=
  columnWidth ((timingData i).curvature/4) (v i).Δ

theorem bandWidth_pos (v : Family → Budget) (i : Family) : 0 < bandWidth v i :=
  columnWidth_pos (div_pos (timingData i).curvature_pos (by norm_num)) (v i).hΔ

theorem supported_roof (p : Setup) (v : Family → Budget) {κ : ℝ} (hκ : 0 < κ)
    (L : Family → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i)
      {S : Family → Angles → ℝ} {Y : Family → Angles → Divergence.Point},
      p.cell N q ε F p₀ P T U τ a x d → Arrival N q F p₀ T U u →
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
      let width := fun i => bandWidth v i*ε^6
      let R := roof T (ε^50) width S place
      Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts time place ∧
      face R \ u.dom = contacts time place ∧ (∀ i y, R (place i y) y = time i y) := by
  have hk (i : Family) : 0 < (timingData i).curvature/4 :=
    div_pos (timingData i).curvature_pos (by norm_num)
  let M := fun i => firstCost i p.L p.ρ (p.M i)
  filter_upwards [p.roof_floor,p.measured_entrance L,
    eventually_all.mpr (fun i => p.placed_plateau i (v i) (M i) (bandWidth v i)),
    eventually_all.mpr (fun i => (v i).column_graph i (hk i) hκ (M i))]
    with ε floor get flat band
  intro N q F p₀ P T U τ a x d ξ u w S Y cell arr strips B f high low supports g time place width R
  obtain ⟨_,start,_,src⟩ := get u w cell high low
  have hh := pow_pos cell.time.pos 50
  have wide (i) : 0 < width i := mul_pos (bandWidth_pos v i) (pow_pos cell.time.pos 6)
  have part (i : Family) :
      ContDiff ℝ 10 (S i) ∧ ContDiff ℝ 10 (place i) ∧
      (∀ j y, place i (turn j y) = place i y) ∧
      (∀ p q, Cauchy.top (lift (ε^50) (width i) (S i) (place i)) p -
        Cauchy.top (lift (ε^50) (width i) (S i) (place i)) q ≤ 1/64*dist p q) ∧
      (∀ x y, |x-place i y| < width i → ∀ t ∈ Ico 0 (time i y), FullAtlas.event t x y ∈ u.dom) ∧
      (∀ x y, |x-place i y| < width i → T x = τ i) ∧
      (∀ y, 0 < S i y) ∧ (∀ j y, S i (turn j y) = S i y) := by
    obtain ⟨l,b,r,hr,sub,left,right,lo,up,⟨h⟩⟩ := supports i
    obtain ⟨gap,t,strip⟩ := strips i
    obtain ⟨n,I,Z,A,W,X,c⟩ := high i
    obtain ⟨s,e,min,max,graph⟩ := g.graphs i
    have localSource := (src i).restrict sub
    have init (y : Icc l b) :
        dist ((f i).args (atLabel (B i).start y)) (MHD.rest,0) ≤ M i*ε :=
      (c.points _ (left_mem_Icc.mpr (B i).time) _ (sub y.property)).first
    obtain ⟨_,st,sx,per,slope,cols⟩ :=
      band i h (start i) hr left right lo up localSource rfl init min max graph
    exact ⟨st.of_le (by decide),sx,per,slope,cols,
      flat i h cell strip gap localSource init,fun y => min.trans_le (graph.bounds y).1,
      fun j y => graph.periodic j y⟩
  have base := floor cell
  have pos := fun i => (part i).2.2.2.2.2.2.1
  have perS := fun i => (part i).2.2.2.2.2.2.2
  have perX := fun i => (part i).2.2.1
  have slopes := fun i => (part i).2.2.2.1
  have incl := fun i => (part i).2.2.2.2.1
  have near := fun i => (part i).2.2.2.2.2.1
  have sT : ContDiff ℝ 10 T :=
    cell.ready.tops.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨Cauchy.CuspRoof.admissible hh base cell.ready.tops.slope pos perS perX slopes,
    Cauchy.CuspRoof.smooth sT (fun i => (part i).1) (fun i => (part i).2.1),
    Cauchy.CuspRoof.exact_face hh base pos wide near
      cell.ready.formation.endpoints.separation.time.injective (roof_old arr)
      incl (g.boundary_points (fun _ => rfl))⟩

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.supported_roof
