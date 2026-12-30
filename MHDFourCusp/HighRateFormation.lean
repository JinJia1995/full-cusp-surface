import MHDFourCusp.HighDelay
import MHDFourCusp.HighRateRestart

/-!
# Four conditional cusp formations with a fixed timing constant

The incoming Cauchy construction precedes the choice of the four
extensions. A candidate chart must continue as long as its minimum
spacing has a positive lower bound. Its quantitative hypothesis
concerns the collar and the direct energy on a trial prefix. The
conclusion gives the order of the four endpoints and the error in
each endpoint relative to the corresponding plane time.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem Arrival Localized SmallData)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open OrderChoice (Setup)

structure Extension (P₁ : FullBoundary.Problem 2 State) (B : Box) (f g : PressureRows.Chart)
    (i : Family) (ε A M : ℝ) (n : ℕ) : Prop where
  matches_face : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  slices : SliceTest P₁ B g i ε A M n
  progress : Progress P₁ B g ε

def timingConstant (p : Setup) (Y : Family → ℝ) (i : Family) :=
  (Leading.shift i p.L p.ρ + (51/49)*(p.K i + modulusPrice i (Y i)))/i.k

def OrderedFormation (p : Setup) (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (A W X A₀ M₀ Y : Family → ℝ) : Prop :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ w : ∀ i, Reference ε 1 p.R U τ a x i,
        (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
            (box ε (τ i) p.label) u (w i)) ∧
        ∀ g : Family → PressureRows.Chart,
          (∀ i, Extension (perturbedProblem ε ξ) (box ε (τ i) p.label) (chart u (w i) p.ρ)
            (g i) i ε (A₀ i) (M₀ i) n) →
          ∃ b : Family → Box, StrictAnti (fun i => (b i).stop) ∧
            ∀ i, (b i).start = τ i - ε^50 ∧
              (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
              |(b i).stop - τ i| ≤ timingConstant p Y i * ε^51 ∧
              |sInf (Set.range (TerminalTrace.delay (box ε (τ i) p.label) (chart u (w i) p.ρ))) -
                ((b i).stop - (b i).start)| ≤ delayCost i (Y i) * ε^72 * Real.sqrt ε ∧
              TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (Y i/ε)

variable {p : Setup} {n N q p₀ P : ℕ} {ε F : ℝ} {A W X A₀ M₀ Y : Family → ℝ}

set_option maxHeartbeats 1200000 in
theorem formation (hh : p.high n N q ε F p₀ P A W X)
    (hn : 16 ≤ n) (hq : 54 ≤ q) (hY : ∀ i, 0 < Y i) (hu : ε ≤ 1)
    (hgap : ε < PlaneEndpoint.gap)
    (hc : ∀ i, Criterion i ε p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (Y i) (A₀ i) (M₀ i)) :
    OrderedFormation p n N q ε F p₀ P A W X A₀ M₀ Y := by
  obtain ⟨T,U,τ,a,x,d,I,Z,h,_,_,sol⟩ := hh
  refine ⟨T,U,τ,a,x,d,I,Z,h,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  choose w hchoice using hall
  have hin (i : Family) : PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
        (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
        (box ε (τ i) p.label) u (w i) := by
    obtain ⟨hg,_,_,_,_,_,cell,_⟩ := hchoice i
    exact ⟨hg,cell⟩
  refine ⟨u,arr,w,hin,?_⟩
  intro g hs
  have restart (i : Family) :
      Restartable i ε (p.κ i) (Y i/ε) (perturbedProblem ε ξ)
        (box ε (τ i) p.label) (chart u (w i) p.ρ) (g i) := by
    obtain ⟨hg,t,entrance,_,_,rates,cell,_⟩ := hchoice i
    exact cell.restart_of_slices h entrance hg p.width (box_fits h.time.pos _ p.label)
      hq (hc i) (hs i).matches_face (hs i).position (hs i).branch_eq rates hn
      (hs i).slices (hs i).progress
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
  obtain ⟨_,t,_,_,_,rates,_⟩ := hchoice i
  have prediction := (last i).prediction h.time (box_fits h.time.pos _ p.label)
    p.width p.range.1 (hin i).2.clock (hin i).2.strip rates (cap i) (dyn.contact.mp hz)
  exact prediction.sharp h.time.pos hu (p.constants i).2.2.2.1.le
    (div_pos (hY i) h.time.pos).le (trace_scaled_le (hY i) h.time.pos hu) (cap i)

end MHDFourCusp.Terminal.EntranceCell.Compression
end
