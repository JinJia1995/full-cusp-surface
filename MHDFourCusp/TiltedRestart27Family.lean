import MHDFourCusp.TiltedRestart27Measure
import MHDFourCusp.TiltedRestart27Bracket
import MHDFourCusp.TiltedMovingSoftFour

/-!
# One sequence of four measured physical charts for every integer order

The choices of angular and physical radius precede the common
comparison order. Each output solution corresponds to the actual
perturbation, with no longitudinal support restriction.
-/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 11500
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (label)
open MHD.CartesianEnergy (Arrival SmallData perturbedProblem)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget
  ContactGraph Source coreWidth coreWidth_pos)
open MHD.PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

def pencilWidth (v : Family → Budget) (i : Family) : ℝ :=
  coreWidth i (curvatureCost i) (v i).Δ

theorem pencilWidth_pos (v : Family → Budget) (i : Family) : 0 < pencilWidth v i :=
  coreWidth_pos i (curvatureCost_pos i) (v i).hΔ

theorem measurements (k : ℕ) :
    ∃ p : Setup, ∃ v : Family → Budget, ∃ n : ℕ, 15 ≤ n ∧ k ≤ n ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d, ∃ cap : Family → ℝ, (∀ i, 0 ≤ cap i) ∧
      p.cell N q ε F p₀ P T U τ a x d ∧ (∀ y, 2*ε^50 < T y) ∧
      ∀ ξ, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ (S : Family → Angles → ℝ) (Y : Family → Angles → Divergence.Point),
      ∀ i, let t₀ := τ i-ε^50
           let time := fun z => t₀+S i z
           let pos := fun z => PressureRows.label (Y i z)
           0 < t₀ ∧ (∀ y, |y-x i| ≤ (pencilWidth v i+1)*ε^6 → T y = τ i) ∧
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
  obtain ⟨p,κ,_,L,R,_,orders⟩ := controlled_unbounded
  obtain ⟨m,n,hm,hm',hn,_,A,D,X,_,base,v,_,get⟩ := orders (k+7)
  refine ⟨p,v,n,by omega,by omega,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,hF,hP,solved⟩ := get N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  filter_upwards [solved,p.roof_floor,p.measured_for_limit v L (fun i => pencilWidth v i+1)]
    with ε actual floor transfer
  obtain ⟨T,U,τ,a,x,d,I,Z,cap,hcap,cell,all⟩ := actual
  refine ⟨T,U,τ,a,x,d,cap,hcap,cell,floor cell,?_⟩
  intro ξ loc small zero
  obtain ⟨u,arr,w,info,S,Y,g,support⟩ := all ξ loc small zero
  refine ⟨u,arr,S,Y,transfer u w k cap cell ?_ ?_ ?_ ?_ g⟩
  · intro i
    obtain ⟨gap,⟨t,strip,_⟩,_⟩ := info i
    exact ⟨gap,t,strip⟩
  · exact fun i => ⟨n,I i,Z i,A i,D i,X i,(info i).2.2.1⟩
  · exact fun i => (info i).2.2.2.1
  intro i
  obtain ⟨l,b,r,hr,sub,left,right,lo,up,h,cost⟩ := support i
  refine ⟨l,b,r,hr,sub,left,right,lo,up,⟨h,?_⟩⟩
  intro z t late s hs y β len
  exact (cost z).2 late s hs y β (len.trans (le_max_right _ _))

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.measurements
