import MHDFourCusp.TiltedUnboundedFour
import MHDFourCusp.TiltedSafeRoof
import MHDFourCusp.FirstSetup

/-!
# Joint physical geometry from smooth nonlocalized Cauchy data

The same actual development and the same supported pencils give all
three conclusions. N and the perturbation exponent are finite, and
chosen before the amplitude. The background and plane datum in this
theorem are the original fixed ones. The pencils are retained, so the
physical residue can be evaluated on exactly these contacts.
-/
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development Greatest unionDom)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem Arrival SmallData)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget
  FourGraphs absoluteTime absolutePosition coreWidth coreWidth_pos)
open Cauchy (contacts Admissible under face OrderedEvents Joined)
open Cauchy.CuspRoof (roof lift)
open scoped ContDiff
open Family


theorem smooth_surfaces (k : ℕ) :
    ∃ p : Setup, ∃ κ > (0:ℝ), ∃ (L : Family → ℝ) (v : Family → Budget) (m n : ℕ),
    k ≤ m ∧ 32 ≤ m ∧ 2*m+7 ≤ n ∧ p.n₀ ≤ n ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P P₁ : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      p.cell N q ε F p₀ P₁ T U τ a x d ∧
      ∀ ξ, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Greatest u ∧
        u.dom = unionDom (perturbedProblem ε ξ) ∧ Arrival N q F p₀ T U u ∧
      ∃ (w : ∀ i, Reference ε 1 p.R U τ a x i)
        (S : Family → Angles → ℝ) (Y : Family → Angles → Divergence.Point),
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      FourGraphs u f (fun i => (B i).start) ε κ S Y ∧
      (∀ i, 0 < (B i).start ∧
        (∃ I Z A W X,
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
            I Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) ∧
        Dilation.Measured (B i) (f i) (w i) 13 (L i) ∧
        ∃ l b : Strip.Point 2, ∃ r > (0:ℝ), Icc l b ⊆ Icc (B i).lo (B i).hi ∧
          l 0 = -r ∧ b 0 = r ∧ (∀ j : Fin 2, l j.succ = 0) ∧
          (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
          ∃ h : CenteredPencil u (f i) (B i).start i ε (ε*κ) (v i) l b (S i) (Y i),
            ∀ y, (h.trial y).N = m) ∧
      let time := absoluteTime (fun i => (B i).start) S
      let place := absolutePosition Y
      let width := fun i => safeWidth v i*ε^6
      let R := roof T (ε^50) width S place
      (Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts time place ∧
      face R \ u.dom = contacts time place ∧ (∀ i y, R (place i y) y = time i y) ∧
      (∀ z ∈ under R, u.sol z ∈ oblique ∧ MaterialPath.physicalDiv u z = 0 ∧
        (0 < Cartesian.time 2 z → ContDiffAt ℝ ∞ u.sol z ∧ Divergence.SolvesAt u.sol z ∧
          Divergence.divB u.sol z = 0) ∧
        ∀ v : State, 1/128*‖v‖^2 ≤ metric (u.sol z) v v -
          ∑ j : Fin 3, fderiv ℝ (Cauchy.top R) z (Divergence.dx j) *
            metric (u.sol z) (symbol j (u.sol z) v) v)) ∧
      let C := PlaneEndpoint.budget p.C + 3
      (OrderedEvents time place ∧
      ∀ i : Family,
        let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
        let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
        ContDiff ℝ 11 (time i) ∧ ContDiff ℝ 10 (place i) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j eT z‖ ≤ C*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ C*ε) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*C*ε ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2) ∧
      ∃ t > (0:ℝ), Joined.Minimum time t ∧
        (∀ i y, t = time i y → i = rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ z, 0 ≤ Cartesian.time 2 z → Cartesian.time 2 z < b → z ∈ u.dom} t ∧
        ∀ x y, (FullAtlas.event t x y ∉ u.dom ↔ ∃ i, t = time i y ∧ x = place i y) ∧
          (FullAtlas.event t x y ∉ u.dom ↔ t = time rightFast y ∧ x = place rightFast y) := by
  obtain ⟨p,κ,hκ,L,_,_,orders⟩ := supported_unbounded
  obtain ⟨m,n,km,hm,hn,hn₀,A,W,X,_,_,v,_,useData⟩ := orders k
  refine ⟨p,κ,hκ,L,v,m,n,km,hm,hn,hn₀,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P₁,hF,hP,actual⟩ := useData N hN q hq
  obtain ⟨Q,_,last⟩ := p.supported_first v κ L (by omega : 21 ≤ N)
  refine ⟨F,p₀,max P₁ Q,P₁,hF,hP.trans_le (le_max_left _ _),?_⟩
  filter_upwards [actual,p.measured_entrance L,last,p.supported_timing v,
    p.supported_safe v hκ L (by omega : 3 ≤ N),Ioc_mem_nhdsGT zero_lt_one]
    with ε full get first timing safe he
  obtain ⟨T,U,τ,a,x,d,I,Z,cell,solve⟩ := full
  refine ⟨T,U,τ,a,x,d,cell,?_⟩
  intro ξ loc small div
  obtain ⟨u,arr,w,data,S,Y,g,center⟩ :=
    solve ξ loc (small.weaken_power he (le_max_left P₁ Q)) div
  let B := fun i => box ε (τ i) p.label
  let f := fun i => chart u (w i) p.ρ
  have high (i) : ∃ n I Z A W X,
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        I Z p.J (p.O i) p.n₀ A W X (B i) u (w i) :=
    ⟨n,I i,Z i,A i,W i,X i,(data i).2.2.1⟩
  have low (i) := (data i).2.2.2.1
  have strips (i) : PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
      ∃ t : Selection i ((w i).ch.state (τ i,a i)) (denom i ε),
        EntranceStrip N q p.ρ u d (w i) t := by
    obtain ⟨t,entrance,_⟩ := (data i).2.1
    exact ⟨(data i).1,t,entrance⟩
  have support (i) : ∃ l b : Strip.Point 2, ∃ r > (0:ℝ), Icc l b ⊆ Icc (B i).lo (B i).hi ∧
      l 0 = -r ∧ b 0 = r ∧ (∀ j : Fin 2, l j.succ = 0) ∧
      (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
      Nonempty (CenteredPencil u (f i) (B i).start i ε (ε*κ) (v i) l b (S i) (Y i)) := by
    obtain ⟨l,b,r,hr,sub,left,right,lo,up,c,_⟩ := center i
    exact ⟨l,b,r,hr,sub,left,right,lo,up,⟨c⟩⟩
  have start := (get u w cell high low).2.1
  refine ⟨u,arr.greatest,arr.union,arr,w,S,Y,g,?_,?_,?_,?_⟩
  · exact fun i => ⟨start i,⟨I i,Z i,A i,W i,X i,(data i).2.2.1⟩,low i,center i⟩
  · exact safe u w cell arr (by omega) div strips high low support g
  · exact timing u w cell strips high low support
  exact first u w cell arr.greatest loc (small.weaken_power he (le_max_right P₁ Q))
    div strips high low support g

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.smooth_surfaces
