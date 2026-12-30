import MHDFourCusp.HighTrialCell

/-!
# A conditional theorem with all budgets fixed from the data

After the Cauchy construction, it remains to verify an estimate of
the increase on trial intervals and a continuation property for
positive durations. Both appear in Continuation. The four physical
incoming intervals are obtained before the continuation hypotheses.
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

def TrialFormation (p : Setup) (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (A W X C Y : Family → ℝ) : Prop :=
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
          (∀ i, Continuation (perturbedProblem ε ξ) (box ε (τ i) p.label) (chart u (w i) p.ρ)
            (g i) i ε (2*A i) (C i) (W i) n) →
          ∃ b : Family → Box, StrictAnti (fun i => (b i).stop) ∧
            ∀ i, (b i).start = τ i - ε^50 ∧
              (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
              |(b i).stop - τ i| ≤ timingConstant p Y i * ε^51 ∧
              |sInf (Set.range (TerminalTrace.delay (box ε (τ i) p.label) (chart u (w i) p.ρ))) -
                ((b i).stop - (b i).start)| ≤ delayCost i (Y i) * ε^72 * Real.sqrt ε ∧
              TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (Y i/ε)


variable {p : Setup} {n N q p₀ P : ℕ} {ε F : ℝ} {A W X C Y : Family → ℝ}

theorem trial_formation
    (h : OrderedFormation p n N q ε F p₀ P A W X (fun i => 2*A i)
      (fun i => ceiling (C i) (W i)) Y)
    (hn : 16 ≤ n) (hu : ε ≤ 1) (ha : ∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i))
    (hr : ∀ i, ReserveSmall i ε p.ρ p.L (p.κ i) (p.M i) p.J)
    (hc : ∀ i, CloseSlices i p.δ (2*A i) (ceiling (C i) (W i)) ε) :
    TrialFormation p n N q ε F p₀ P A W X C Y := by
  obtain ⟨T,U,τ,a,x,d,I,Z,H,sol⟩ := h
  refine ⟨T,U,τ,a,x,d,I,Z,H,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,w,hin,hform⟩ := sol ξ loc sz div
  refine ⟨u,arr,w,hin,fun i => (hin i).2.automatic_prefixes,?_⟩
  intro g hg
  exact hform g fun i => (hin i).2.extension hn hu (show A i ≤ 2*A i by linarith only [(ha i).1])
    (ha i).2.1 (mc i) (hr i) (hc i) (hg i)

def TrialOrders (p : Setup) (C : Family → ℝ) :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), TrialFormation p n N q ε F p₀ P A W X C Y

theorem trial_orders (h : AllOrders p)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) :
    TrialOrders p C := by
  intro n hn
  have hs := (p.order .leftFast).size.trans hn
  obtain ⟨A,W,X,hw,h₀⟩ := h n hn
  refine ⟨A,W,X,hw,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,h₁⟩ := h₀ N hN q hq
  obtain ⟨Y,hY,h₂⟩ := h₁ (fun i => 2*A i) (fun i => ceiling (C i) (W i))
  have hr := eventually_all.mpr (fun i =>
    reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos)
  have hc := eventually_all.mpr (fun i =>
    close_slices i p.δ (2*A i) (ceiling (C i) (W i)) p.label)
  refine ⟨F,k,P,hF,hP,Y,hY,?_⟩
  filter_upwards [h₂,hr,hc,Ioo_mem_nhdsGT zero_lt_one] with ε hh hm ht hu
  exact trial_formation hh (by omega) hu.2.le hw mc hm ht

theorem four_from_trials : ∃ (p : Setup) (C : Family → ℝ),
    (∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) ∧
    TrialOrders p C := by
  obtain ⟨p,h⟩ := four_from_slices
  obtain ⟨C,hc⟩ := p.mass_controls
  exact ⟨p,C,hc,trial_orders h hc⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
