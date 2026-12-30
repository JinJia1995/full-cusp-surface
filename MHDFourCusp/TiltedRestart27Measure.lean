import MHDFourCusp.TiltedMovingSoftMaximal
import MHDFourCusp.TiltedRestart27Shifted
import MHDFourCusp.TiltedMovingHigh
import MHDFourCusp.TiltedMovingPlane
import MHDFourCusp.TiltedContactMatch
import MHDFourCusp.TiltedContactBase

/-!
# Measuring the smooth approximating cusps on one physical solution

All estimates use the same selected centered pencil on the actual
low-order subcell. In particular the position, the slope, the
pressure entrance and the physical width are coupled. Each family
uses a budget chosen before the amplitude and the datum.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 190000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection label)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.CartesianEnergy.FiniteLimit (positive_order_shift)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget
  FourGraphs ContactGraph Source)
open MHD.PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

def entranceCharge (p : Setup) (i : Family) : ℝ := firstCost i p.L p.ρ (p.M i)

def curvatureCost (i : Family) : ℝ := (timingData i).curvature/4

theorem curvatureCost_pos (i : Family) : 0 < curvatureCost i :=
  div_pos (timingData i).curvature_pos (by norm_num)

theorem measured_for_limit (p : Setup) (v : Family → Budget) (L W : Family → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i)
      {S : Family → Angles → ℝ} {Y : Family → Angles → Divergence.Point} {κ : ℝ} (k : ℕ) (cap : Family → ℝ),
      p.cell N q ε F p₀ P T U τ a x d →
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
        (∃ h : CenteredPencil u (f i) (B i).start i ε (ε*κ) (v i) l b (S i) (Y i),
          ∀ z, let t := h.trial z
               MHD.PressureWord.Top.Joint.Cut.HighField l b t.q t.F ε t.T (k+7) (cap i))) →
      FourGraphs u f (fun i => (B i).start) ε κ S Y →
      ∀ i, let t₀ := τ i-ε^50
           let time := fun z => t₀+S i z
           let pos := fun z => PressureRows.label (Y i z)
           0 < t₀ ∧ (∀ y, |y-x i| ≤ W i*ε^6 → T y = τ i) ∧
           (∀ z, |pos z-x i| ≤ ε^24) ∧ (∀ j z, pos (Terminal.turn j z) = pos z) ∧
           ContDiff ℝ 11 time ∧ ContDiff ℝ 11 pos ∧
           (∀ z j, j ≤ 11 →
             ‖iteratedFDeriv ℝ j (fun y => time y-τ i) z‖ ≤ ε^16 ∧
             ‖iteratedFDeriv ℝ j (fun y => pos y-x i) z‖ ≤ ε^16) ∧
           ∃ (q₀ : PressureRows.Chart) (l b : Strip.Point 2) (ρ κ' c A low hi : ℝ),
             0 < ρ ∧ l 0 = -ρ ∧ b 0 = ρ ∧
             (∀ a : Fin 2, l a.succ = 0) ∧ (∀ a : Fin 2, b a.succ = 2*Real.pi) ∧
             Source u q₀ t₀ ε c (curvatureCost i) A l b ∧ q₀.e = (fixedEigen i).scaled ε ∧
             (∀ y : Icc l b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ p.entranceCharge i*ε) ∧
             0 < low ∧ hi ≤ 2*ε^50 ∧ ContactGraph u q₀ t₀ κ' low hi (S i) (Y i) ∧
             (∃ h : CenteredPencil u q₀ t₀ i ε κ' (v i) l b (S i) (Y i),
          ∀ z, let t := h.trial z
               MHD.PressureWord.Top.Joint.Cut.HighField l b t.q t.F ε t.T (k+7) (cap i)) := by
  filter_upwards [p.measured_entrance L,
    eventually_all.mpr (fun i => p.plane_plateau i (W i)),
    eventually_all.mpr (fun i => p.placement i (v i) (p.entranceCharge i)),
    eventually_all.mpr (fun i => (v i).periodic_coordinates i (curvatureCost_pos i)),
    eventually_all.mpr (fun i => p.placement_ten i (v i)),
    eventually_all.mpr (fun i => measured_eleven i (v i) p.ρ p.L (p.M i))]
    with ε get flat near period ten eleven
  intro N q F p₀ P T U τ a x d ξ u w S Y κ k cap cell strips B f high low support graphs
  obtain ⟨_,start,_,src⟩ := get u w cell high low
  intro i t₀ time pos
  obtain ⟨l,b,r,hr,sub,left,right,lo,up,⟨h,cost⟩⟩ := support i
  obtain ⟨gap,t,strip⟩ := strips i
  obtain ⟨n,I,Z,A,W',X,c⟩ := high i
  obtain ⟨s,e,min,max,graph⟩ := graphs.graphs i
  have localSource := (src i).restrict sub
  have init (y : Icc l b) :
      dist ((f i).args (atLabel (B i).start y)) (MHD.rest,0) ≤ p.entranceCharge i*ε :=
    (c.points _ (left_mem_Icc.mpr (B i).time) _ (sub y.property)).first
  obtain ⟨st,_,_,bounds,_⟩ := ten i h cell strip gap (high i) (low i) hr sub left right lo up
  obtain ⟨_,sp,bound⟩ := eleven i h c (low i) (start i) hr sub left right lo up
  have per := period i h hr left right localSource (fun j z => graph.periodic j z)
  refine ⟨start i,flat i cell strip gap,near i h cell strip gap localSource init,
    fun j z => (per j z).2,st,sp,?_,f i,l,b,r,ε*κ,i.k/2,L i,s,e,hr,left,right,lo,up,
    localSource,rfl,init,min,max,graph,⟨h,cost⟩⟩
  intro z j hj
  by_cases hj' : j ≤ 10
  · exact bounds z j hj'
  obtain rfl : j = 11 := by omega
  constructor
  · change ‖iteratedFDeriv ℝ 11 (fun y => t₀+S i y-τ i) z‖ ≤ _
    rw [positive_order_shift (S i) t₀ (τ i) 10]
    exact (bound z).1
  · have eq : (fun y => pos y-x i) = fun y => 0+pos y-x i := by simp
    rw [eq,positive_order_shift pos 0 (x i) 10]
    exact (bound z).2

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.measured_for_limit
