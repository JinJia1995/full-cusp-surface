import MHDFourCusp.TiltedCollarActual

/-!
# All four physical collars of one Cauchy development

The high entrance order, derivative costs and disk widths can be chosen
in this order. Neither the Cauchy perturbation nor the angular clock
enters the constants. This result uses the smooth localized Cauchy
construction. It concerns the outer part of the pressure cells.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open FullBoundary (Development)
open MHD.PressureWord

namespace OrderChoice.Setup

variable (p : Setup)

/-- The family quantifier is inside the existential for u. Both the
ordinary incoming comparison and the full physical disk refer to it. -/
def high_with_sides_for (dataSet : (PressureEnergy.Space → State) → Prop)
    (n m N q : ℕ) (ε F η : ℝ) (p₀ P : ℕ)
    (A W X Δ D C : Family → ℝ) : Prop :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    ∀ ξ, dataSet ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∀ i, ∃ w : Reference ε 1 p.R U τ a x i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i w ∧
        ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
          let B := box ε (τ i) p.label
          let f := actualChart u w p.ρ t
          EntranceStrip N q p.ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
          StrongCompression i τ p.ρ p.L (p.A i) (p.B i) u f ∧
          Rates ε p.ρ (p.K i) τ i f ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) B u w ∧
          SideControl u w p.ρ p.δ (Δ i) η (A i) (D i) (C i) m B

def high_with_sides (n m N q : ℕ) (ε F η : ℝ) (p₀ P : ℕ)
    (A W X Δ D C : Family → ℝ) : Prop :=
  p.high_with_sides_for Localized n m N q ε F η p₀ P A W X Δ D C

def all_sides_for (dataSet : (PressureEnergy.Space → State) → Prop) : Prop :=
  ∃ ξ₀ : ℝ, CartesianEnergy.Ball ξ₀ ∧
    ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
      ∀ m ≥ 4, 2*m+7 ≤ n → ∀ η ∈ Ioc (0:ℝ) ξ₀,
        ∀ Δ : Family → ℝ, (∀ i, 0 < Δ i) →
        ∃ D C : Family → ℝ, (∀ i, 0 ≤ D i ∧ 0 ≤ C i) ∧
          ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
            ∀ᶠ ε in 𝓝[>] (0:ℝ), p.high_with_sides_for dataSet n m N q ε F η p₀ P A W X Δ D C

def all_sides : Prop := p.all_sides_for Localized

theorem sides_for (dataSet : (PressureEnergy.Space → State) → Prop)
    (h : p.all_orders_for dataSet) : p.all_sides_for dataSet := by
  obtain ⟨ξ₀,ball⟩ := CartesianEnergy.exists_ball
  refine ⟨ξ₀,ball,?_⟩
  intro n hn
  obtain ⟨A,W,X,hb,run⟩ := h n hn
  refine ⟨A,W,X,hb,?_⟩
  intro m hm hmn η hη Δ hΔ
  choose D hD C hC prep using fun i => HighCell.actual_side_threshold
    (L := p.L) (M := p.M i) i (hΔ i) p.label p.width (hb i).1 hm ball hη.1 hη.2
  refine ⟨D,C,fun i => ⟨hD i,hC i⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,hF,hP,ev⟩ := run N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  filter_upwards [ev,eventually_all.mpr prep] with ε hε side
  obtain ⟨T,U,τ,a,x,d,I,Z,H,_,_,solve⟩ := hε
  refine ⟨T,U,τ,a,x,d,I,Z,H,?_⟩
  intro ξ loc small div
  obtain ⟨u,arr,each⟩ := solve ξ loc small div
  refine ⟨u,arr,?_⟩
  intro i
  obtain ⟨w,hg,t,g,hs,hw,hr,cell,_⟩ := each i
  exact ⟨w,hg,t,g,hs,hw,hr,cell,
    side i H g hg (by omega) hmn arr.greatest (box_fits H.time.pos _ p.label) cell⟩

theorem sides (h : p.all_orders) : p.all_sides := p.sides_for Localized h

/-- No side estimates or continuation hypotheses are supplied here. -/
theorem sides_from_data : ∃ p : Setup, p.all_sides := by
  obtain ⟨p,h⟩ := high_from_data
  exact ⟨p,p.sides h⟩

end OrderChoice.Setup

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.sides
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.sides_from_data

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.sides_for
