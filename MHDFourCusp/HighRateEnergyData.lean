import MHDFourCusp.HighRateEnergy

/-!
# Conditional formation from the running energy

The local continuation property refers to physical solutions.
On each trial prefix the test asks for an admissible multiplier
and bounds on the collar and the associated running energy.
The four entrance charts belong to the same development.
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

def EnergyFormation (p : Setup) (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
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
          (∀ i, EnergyExtension (perturbedProblem ε ξ) (box ε (τ i) p.label) (chart u (w i) p.ρ)
            (g i) i ε (A₀ i) (M₀ i) n) →
          ∃ b : Family → Box, StrictAnti (fun i => (b i).stop) ∧
            ∀ i, (b i).start = τ i - ε^50 ∧
              (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
              |(b i).stop - τ i| ≤ timingConstant p Y i * ε^51 ∧
              |sInf (Set.range (TerminalTrace.delay (box ε (τ i) p.label) (chart u (w i) p.ρ))) -
                ((b i).stop - (b i).start)| ≤ delayCost i (Y i) * ε^72 * Real.sqrt ε ∧
              TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (Y i/ε)

variable {p : Setup} {n N q p₀ P : ℕ} {ε F : ℝ} {A W X A₀ M₀ Y : Family → ℝ}
  {C Z : Family → ℝ}

theorem energy_formation
    (h : OrderedFormation p n N q ε F p₀ P A W X A₀ (fun i => C i*M₀ i) Y)
    (hn : 16 ≤ n) (he : 0 < ε) (hu : ε ≤ 1)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i))
    (hr : ∀ i, ReserveSmall i ε p.ρ p.L (p.κ i) (p.M i) p.J)
    (hb : ∀ i, Bridge i p.δ (A₀ i) (C i) (M₀ i) (Z i) ε) :
    EnergyFormation p n N q ε F p₀ P A W X A₀ M₀ Y := by
  obtain ⟨T,U,τ,a,x,d,I,V,h₁,sol⟩ := h
  refine ⟨T,U,τ,a,x,d,I,V,h₁,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,w,hin,hform⟩ := sol ξ loc sz div
  refine ⟨u,arr,w,hin,?_⟩
  intro g hs
  apply hform g
  intro i
  have hf := box_fits he (τ i) p.label
  have hr' := (hin i).2.reserve he (hr i)
  exact ⟨(hs i).matches_face,(hs i).position,(hs i).branch_eq,
    (hs i).test.slices he hu hn hf.left hf.right (hs i).matches_face
      (hs i).branch_eq hr' (mc i) (hb i),(hs i).progress⟩

def EnergyOrders (p : Setup) :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ A₀ M₀ : Family → ℝ, ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), EnergyFormation p n N q ε F p₀ P A W X A₀ M₀ Y

theorem energy_orders (p : Setup) (h : AllOrders p) : EnergyOrders p := by
  obtain ⟨C,mc⟩ := p.mass_controls
  intro n hn
  have hs := (p.order .leftFast).size.trans hn
  obtain ⟨A,W,X,hw,h₀⟩ := h n hn
  refine ⟨A,W,X,hw,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,hF,hP,h₁⟩ := h₀ N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  intro A₀ M₀
  obtain ⟨Y,hY,h₂⟩ := h₁ A₀ (fun i => C i*M₀ i)
  choose Z _ hb using fun i => bridge i p.δ (A₀ i) (C i) (M₀ i) p.label
  have hr := eventually_all.mpr (fun i =>
    reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos)
  refine ⟨Y,hY,?_⟩
  filter_upwards [h₂,hr,eventually_all.mpr hb,Ioo_mem_nhdsGT zero_lt_one] with ε hh hm ht hu
  exact energy_formation hh (by omega) hu.1 hu.2.le mc hm ht

theorem four_from_energy : ∃ p : Setup, EnergyOrders p := by
  obtain ⟨p,h⟩ := four_from_slices
  exact ⟨p,energy_orders p h⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
