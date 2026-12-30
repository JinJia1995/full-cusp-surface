import MHDFourCusp.HighCauchyWithTrial
import MHDFourCusp.PositivePrefixWithMagnetic

/-! Attach the buffered slices to the same Cauchy construction that
supplies the entrance cells and trial estimates. The initial bounds
and the regular-reference data are retained for each actual family. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open FullBoundary (Development)
open PressureEnergy (Box event)
open MHD.PressureWord
open Compression
open scoped Topology

namespace OrderChoice.Setup

variable (p : Setup)

def high_with_magnetic_slices (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (A W X C Wb η : Family → ℝ) : Prop :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∀ i, ∃ w : Reference ε 1 p.R U τ a x i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i w ∧
        ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
          let B := box ε (τ i) p.label
          let f := chart u w p.ρ
          EntranceStrip N q p.ρ u d w t ∧ Rates ε p.ρ (p.K i) τ i (actualChart u w p.ρ t) ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) B u w ∧
          ReadyFace i B f p.δ ε (p.K i) ∧
          ∀ g : PressureRows.Chart, MatchesFace B f B g →
            (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ) →
            g.e = branch i ε →
            TrialEstimate (perturbedProblem ε ξ) B g i ε (2*A i) (C i) (W i) n ∧
            SliceTest (perturbedProblem ε ξ) B g i ε (2*A i) (ceiling (C i) (W i)) n ∧
            ∀ b > B.start, ∀ j > (0:ℝ),
              (∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g ∧
                j ≤ Top.μ B g s) →
              BufferedSlice u B g b (w.Φ (B.start,B.lo 0)-Wb i/2)
                (w.Φ (B.start,B.hi 0)+Wb i/2) (η i) ∧
              (∀ s ∈ Ioo B.start b, ∀ z ∈ Icc B.lo B.hi,
                w.Φ (B.start,B.lo 0)-Wb i/2+Wb i/4+(ε^26+ε^49) ≤ g.Φ (event s z) ∧
                g.Φ (event s z)+(ε^26+ε^49) ≤ w.Φ (B.start,B.hi 0)+Wb i/2-Wb i/4) ∧
              ContinuedBufferedBand u b (w.Φ (B.start,B.lo 0)-Wb i/2+Wb i/4)
                (w.Φ (B.start,B.hi 0)+Wb i/2-Wb i/4) ∧
              BufferedEndpoint u B g b (w.Φ (B.start,B.lo 0)-Wb i/2+Wb i/4)
                (w.Φ (B.start,B.hi 0)+Wb i/2-Wb i/4) (ε^26+ε^49) (p.κ i) ∧
              ((∀ z, Divergence.datumDiv ξ z = 0) → IncomingMagnetic u B g b)

def all_orders_with_magnetic_slices (C : Family → ℝ) : Prop :=
  ∀ n ≥ p.n₀, ∃ A W X Wb η : Family → ℝ,
    (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i ∧ 0 < Wb i ∧ 0 < η i ∧
      ∃ K > η i, MHD.CartesianEnergy.Ball K) ∧
    ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), p.high_with_magnetic_slices n N q ε F p₀ P A W X C Wb η

set_option maxHeartbeats 2200000 in
theorem higher_with_magnetic_slices {C : Family → ℝ} (h : p.realized)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) :
    p.all_orders_with_magnetic_slices C := by
  intro n hn
  have hn16 : 16 ≤ n := (by decide : 16 ≤ 32).trans ((p.order .leftFast).size.trans hn)
  obtain ⟨A,W,X,hw,hHigh⟩ := p.higher_with_trial h mc n hn
  obtain ⟨S,Breg,hReg⟩ := Regional.controlled
  choose Wb hWb η hη hbBall hBuffer using fun i =>
    positive_prefix_buffered_slice_with_magnetic (ρ := p.ρ) (L := p.L) (V := p.V i) (Breg := Breg)
      (M := p.M i) (K := p.K i) (G := p.G i) (J := p.J) (O := p.O i)
      (A := A i) (Wₜ := W i) (X := X i) (A₀ := 2*A i) (M₀ := ceiling (C i) (W i))
      (n₀ := p.n₀) (p.spectral i).toRadius p.δ p.label hn16
  refine ⟨A,W,X,Wb,η,fun i => ⟨(hw i).1,(hw i).2.1,(hw i).2.2,hWb i,hη i,hbBall i⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,hε⟩ := hHigh N hN q hq
  obtain ⟨B₀,m₀,L₀,nRef,_,_,_,hRef⟩ := RegularCost.regular_reference N p.radius
  have hRes := eventually_all.mpr (fun i => reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos)
  have hClose := eventually_all.mpr (fun i => close_slices i p.δ (2*A i) (ceiling (C i) (W i)) p.label)
  have hShift := eventually_all.mpr (fun i => tiny_shift i p.L p.ρ)
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [hε,hReg,hRef,hRes,hClose,hShift,eventually_all.mpr (fun i => hBuffer i L₀),
    Ioc_mem_nhdsGT zero_lt_one] with ε hε hReg' hRef' hRes' hClose' hShift' hBuffer' hsmall
  obtain ⟨T,U,τ,a,x,d,I,Z,H,sol⟩ := hε
  have ref := hRef' H.ready
  refine ⟨T,U,τ,a,x,d,I,Z,H,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  refine ⟨u,arr,?_⟩
  intro i
  obtain ⟨w,hg,t,entrance,rates,cell,test⟩ := hall i
  let B := box ε (τ i) p.label
  have fit := box_fits H.time.pos (τ i) p.label
  have ready := ReadyFace.of_cell H.time fit p.width p.range.1 rates cell.toFixedCell.toIncoming.toCell (hShift' i)
  refine ⟨w,hg,t,entrance,rates,cell,ready,?_⟩
  intro g face pos eq
  have trial := test g face pos eq
  have hs := cell.slice_test_from_trial hn16 hsmall.2
    (show A i ≤ 2*A i by linarith only [(hw i).1]) (hw i).2.1
    (mc i) (hRes' i) (hClose' i) face eq trial
  refine ⟨trial,hs,?_⟩
  intro b' hb' j hj hist
  exact hBuffer' i H entrance hg arr ref ⟨S,hReg'⟩ (by omega) (by omega) p.width pos eq
    hb' hj cell (hRes' i) face ready hs hist

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.higher_with_magnetic_slices

