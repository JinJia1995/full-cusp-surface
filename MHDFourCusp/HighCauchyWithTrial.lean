import MHDFourCusp.HighTrialFromCauchy

/-! The exterior cost precedes the entrance threshold. The Cauchy
construction chooses the larger threshold before the perturbation
size and before the reference and continuation charts. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open FullBoundary (Development)
open PressureEnergy (Box)
open MHD.PressureWord
open Compression
open scoped Topology

namespace Dilation

theorem Test.enlarge_bound {i : Family} {ρ L V r ε A A' : ℝ} {n : ℕ}
    (h : Test i ρ L V r ε A n) (ha : A ≤ A') : Test i ρ L V r ε A' n := by
  refine ⟨fun c he hr hN hq => ?_⟩
  obtain ⟨hp,hq'⟩ := h.bound c he hr hN hq
  exact ⟨hp,⟨fun α hα => (hq'.packed α hα).trans ha,
    fun α hα hn => (hq'.position α hα hn).trans ha⟩⟩

end Dilation

namespace OrderChoice.Setup

variable (p : Setup)

def high_with_trial (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (A W X C : Family → ℝ) : Prop :=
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
          ∀ g : PressureRows.Chart, MatchesFace B f B g →
            (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] f.Φ) →
            g.e = branch i ε → TrialEstimate (perturbedProblem ε ξ) B g i ε (2*A i) (C i) (W i) n

def all_orders_with_trial (C : Family → ℝ) : Prop :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), p.high_with_trial n N q ε F p₀ P A W X C

set_option maxHeartbeats 2000000 in
theorem higher_with_trial {C : Family → ℝ} (h : p.realized)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) :
    p.all_orders_with_trial C := by
  intro n hn
  have hn' := (p.order .leftFast).size.trans hn
  obtain ⟨S,Breg,hreg⟩ := Regional.controlled
  choose A₀ hA₀ highTrial using fun i =>
    high_trial_from_cauchy (Breg := Breg) (V := p.V i) (G := p.G i) (n := n) (p.spectral i) p.label (mc i) (p.order i) hn
  choose A' hA' test using fun i => Dilation.high_test i n p.ρ p.L Breg p.radius
  let A := fun i => max (A₀ i) (A' i)
  have hA (i : Family) : 1 ≤ A i := (hA₀ i).trans (le_max_left _ _)
  choose W hW X hX bounds using fun i => trace_costs p.δ p.label (A i) (hA i) n hn'
  choose C₀ hC₀ trial using fun i =>
    highTrial i (A i) (le_max_left _ _) (W i) (hW i) (X i)
  have flat (i : Family) : ∀ᶠ ε in 𝓝[>] (0:ℝ), p.L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨A,W,X,fun i => ⟨hA i,hW i,hX i⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,proof⟩ := h N (by omega) q (by omega)
  obtain ⟨B₀,m₀,L₀,nRef,_,_,_,ref⟩ := RegularCost.regular_reference N p.radius
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [proof,hreg,eventually_all.mpr test,eventually_all.mpr flat,
    ref,eventually_all.mpr (fun i => trial i L₀)] with ε hε hc ht hf hRef hTrial
  obtain ⟨T,U,τ,a,x,d,I,Z,H,_,sol⟩ := hε
  have r := hRef H.ready
  refine ⟨T,U,τ,a,x,d,I,Z,H,fun ξ loc sz div => ?_⟩
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hg,t,g,_,hw,hr,hc₀⟩ := hall i
  let b := box ε (τ i) p.label
  have fit := box_fits H.time.pos (τ i) p.label
  have c := hc₀ b fit
  have ht' := (ht i).enlarge_bound (le_max_right (A₀ i) (A' i))
  have hm := ht'.apply (hA i) H g hg (by omega : n+4 ≤ N) hq ⟨S,hc⟩ (hf i) p.width fit c.toCell
  obtain ⟨hu,hv⟩ := bounds i fit rfl c.energy.top (hm.slices (by omega))
  have cell : HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
      (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) b u w := by
    refine ⟨c,hm,hu,hv,fun l => ?_⟩
    obtain ⟨ψ,hψ,hv,hi⟩ := c.full rfl n hn _ (hA i) l _ (hm.edge (by omega) p.δ)
    exact ⟨ψ,hψ,hv,hi hm.interior⟩
  refine ⟨w,hg,t,g,hr,cell,fun g' face pos eq => ?_⟩
  exact hTrial i H g hg hw arr r p.width ht' hN hq ⟨S,hc⟩ (hf i) cell face pos eq

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.higher_with_trial
