import MHDFourCusp.HighCauchyWithTrial
import MHDFourCusp.HighTrialFour

/-! The four trial inequalities are constructed from the common Cauchy
datum. The only remaining evolution test is the existence of a later
physical prefix when the minimum pressure spacing stays positive. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open OrderChoice (Setup)

structure PositiveSpacingContinuation (P₁ : FullBoundary.Problem 2 State)
    (B : Box) (f g : PressureRows.Chart) (i : Family) (ε : ℝ) : Prop where
  face : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  solution : ∀ j, Function.Periodic g.u (B.shift j)
  coordinate : ∀ j, Function.Periodic g.Φ (B.shift j)
  later : ∀ t ∈ Ioc B.start (B.start + (51/49)*ε^50), ∀ j > (0:ℝ),
    (∀ s ∈ Ico B.start t, s ∈ physicalPrefixes P₁ B g ∧ j ≤ Top.μ B g s) →
    ∃ u ∈ physicalPrefixes P₁ B g, t < u

def CauchyTrialFormation (p : Setup) (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (A W X Y : Family → ℝ) : Prop :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ w : ∀ i, Reference ε 1 p.R U τ a x i,
        (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
            (box ε (τ i) p.label) u (w i)) ∧
        (∀ i, let B := box ε (τ i) p.label
              Icc B.start B.stop ⊆ physicalPrefixes (perturbedProblem ε ξ) B (chart u (w i) p.ρ)) ∧
        ∀ g : Family → PressureRows.Chart,
          (∀ i, PositiveSpacingContinuation (perturbedProblem ε ξ) (box ε (τ i) p.label)
            (chart u (w i) p.ρ) (g i) i ε) →
          ∃ b : Family → Box, StrictAnti (fun i => (b i).stop) ∧
            ∀ i, (b i).start = τ i - ε^50 ∧
              (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
              |(b i).stop - τ i| ≤ timingConstant p Y i * ε^51 ∧
              |sInf (Set.range (TerminalTrace.delay (box ε (τ i) p.label) (chart u (w i) p.ρ))) -
                ((b i).stop - (b i).start)| ≤ delayCost i (Y i) * ε^72 * Real.sqrt ε ∧
              TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (Y i/ε)

variable {p : Setup} {n N q p₀ P : ℕ} {ε F : ℝ} {A W X C Y : Family → ℝ}

set_option maxHeartbeats 1600000 in
theorem trial_formation_from_cauchy (hh : p.high_with_trial n N q ε F p₀ P A W X C)
    (hn : 16 ≤ n) (hq : 54 ≤ q) (hY : ∀ i, 0 < Y i) (hu : ε ≤ 1)
    (hgap : ε < PlaneEndpoint.gap)
    (ha : ∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i))
    (hRes : ∀ i, ReserveSmall i ε p.ρ p.L (p.κ i) (p.M i) p.J)
    (hClose : ∀ i, CloseSlices i p.δ (2*A i) (ceiling (C i) (W i)) ε)
    (hc : ∀ i, Criterion i ε p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (Y i) (2*A i)
      (ceiling (C i) (W i))) :
    CauchyTrialFormation p n N q ε F p₀ P A W X Y := by
  obtain ⟨T,U,τ,a,x,d,I,Z,h,sol⟩ := hh
  refine ⟨T,U,τ,a,x,d,I,Z,h,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  choose w hchoice using hall
  have hin (i : Family) : PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
        (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
        (box ε (τ i) p.label) u (w i) := by
    obtain ⟨hg,t,_,_,cell,_⟩ := hchoice i
    exact ⟨hg,cell⟩
  refine ⟨u,arr,w,hin,fun i => (hin i).2.automatic_prefixes,?_⟩
  intro g hs
  have restart (i : Family) :
      Restartable i ε (p.κ i) (Y i/ε) (perturbedProblem ε ξ)
        (box ε (τ i) p.label) (chart u (w i) p.ρ) (g i) := by
    obtain ⟨hg,t,entrance,rates,cell,test⟩ := hchoice i
    have m := hs i
    have tr := test (g i) m.face m.position m.branch_eq
    have e := cell.extension hn hu (show A i ≤ 2*A i by linarith only [(ha i).1])
      (ha i).2.1 (mc i) (hRes i) (hClose i)
      ⟨m.face,m.position,m.branch_eq,m.solution,m.coordinate,tr,m.later⟩
    exact cell.restart_of_slices h entrance hg p.width (box_fits h.time.pos _ p.label)
      hq (hc i) e.matches_face e.position e.branch_eq rates hn e.slices e.progress
  choose b last using fun i => (restart i).last
  have cap (i : Family) := (last i).duration h.time.pos (hin i).2.strip
    (initial_upper (hin i).2.clock (hc i).ready.shift)
  refine ⟨b,ordered h.ready.formation.endpoints.separation hgap h.time.short
    (fun i => (last i).agrees.time) cap,?_⟩
  intro i
  have final := (last i).formation h.time.pos (p.spectral i) arr.greatest (hin i).2.strip
    (initial_upper (hin i).2.clock (hc i).ready.shift)
  refine ⟨(last i).agrees.time,cap i,?_,
    (last i).delay_estimate h.time.pos (hY i) (hin i).2.strip
      (initial_upper (hin i).2.clock (hc i).ready.shift),final⟩
  obtain ⟨_,_,_,_,_,_,dyn,hz⟩ := final
  obtain ⟨_,t,_,rates,_⟩ := hchoice i
  have prediction := (last i).prediction h.time (box_fits h.time.pos _ p.label)
    p.width p.range.1 (hin i).2.clock (hin i).2.strip rates (cap i) (dyn.contact.mp hz)
  exact prediction.sharp h.time.pos hu (p.constants i).2.2.2.1.le
    (div_pos (hY i) h.time.pos).le (trace_scaled_le (hY i) h.time.pos hu) (cap i)

def CauchyTrialOrders (p : Setup) : Prop :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), CauchyTrialFormation p n N q ε F p₀ P A W X Y

theorem cauchy_trial_orders (h : p.all_orders_with_trial C)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) :
    CauchyTrialOrders p := by
  intro n hn
  have hs := (p.order .leftFast).size.trans hn
  obtain ⟨A,W,X,hw,h₀⟩ := h n hn
  refine ⟨A,W,X,hw,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,h₁⟩ := h₀ N hN q hq
  obtain ⟨Y,hY,h₂⟩ := criteria p (fun i => 2*A i) (fun i => ceiling (C i) (W i))
  have hr := eventually_all.mpr (fun i =>
    reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos)
  have hc := eventually_all.mpr (fun i =>
    close_slices i p.δ (2*A i) (ceiling (C i) (W i)) p.label)
  refine ⟨F,k,P,hF,hP,Y,hY,?_⟩
  filter_upwards [h₁,h₂,hr,hc,Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT PlaneEndpoint.gap_pos] with ε hh hCrit hm ht hu hg
  exact trial_formation_from_cauchy hh (by omega) (by omega) hY hu.2.le hg.2 hw mc hm ht hCrit

theorem four_from_cauchy_trials : ∃ (p : Setup) (C : Family → ℝ),
    (∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) ∧
    CauchyTrialOrders p := by
  obtain ⟨p,h⟩ := OrderChoice.choose_setup
  obtain ⟨C,hc⟩ := p.mass_controls
  exact ⟨p,C,hc,cauchy_trial_orders (p.higher_with_trial h hc) hc⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.four_from_cauchy_trials
