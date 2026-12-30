import MHDFourCusp.HighCauchy
import MHDFourCusp.HighPlaneResidualSquared

/-! Stronger entrance output, with all four residual constants fixed before ε. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Localized SmallData)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff
namespace OrderChoice.Setup
variable (p : Setup)
def highResidualSquared (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (A W X C₀ : Family → ℝ) :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    (∀ i, SmallFactor.Admissible i p.ρ p.L (p.G i) n ε) ∧
    (∀ i, Nonempty (LocalPlan i ε p.ρ p.δ p.L (p.κ i) (p.M i)
      (p.V i) (p.G i) (I i) (Z i) (A i) n (p.O i*ε))) ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∀ i, ∃ w : Reference ε 1 p.R U τ a x i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i w ∧
        ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
          let f := actualChart u w p.ρ t
          let good := fun b => HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) b u w ∧
            b.On (fun y => ∀ α : Word, α.length ≤ 13 →
              ‖(jet α (state (chart u w p.ρ)) y).2.2‖ ≤ (C₀ i+1)*ε^2)
          EntranceStrip N q p.ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
          StrongCompression i τ p.ρ p.L (p.A i) (p.B i) u f ∧ Rates ε p.ρ (p.K i) τ i f ∧
          good (box ε (τ i) p.label) ∧ ∀ b, Fits ε (τ i) p.δ b → b.χ = cutoff p.δ → good b

def all_orders_residual_squared :=
  ∀ n ≥ p.n₀, 13 ≤ n → ∃ A W X C₀ : Family → ℝ,
    (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i ∧ 1 ≤ C₀ i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), p.highResidualSquared n N q ε F p₀ P A W X C₀

set_option maxHeartbeats 850000 in
theorem higher_residual_squared (h : p.realized) : p.all_orders_residual_squared := by
  intro n hn h₁₃
  have hn' := (p.order .leftFast).size.trans hn
  obtain ⟨S,B,hreg⟩ := Regional.controlled
  choose C₀ hC₀ residual using fun i => Dilation.residual_test₂ i p.ρ p.L B 13
  choose A hA test using fun i => Dilation.high_test i n p.ρ p.L B p.radius
  choose W hW X hX bounds using fun i => trace_costs p.δ p.label (A i) (hA i) n hn'
  have flat (i : Family) : ∀ᶠ ε in 𝓝[>] (0:ℝ), p.L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨A,W,X,C₀,fun i => ⟨hA i,hW i,hX i,hC₀ i⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,proof⟩ := h N (by omega) q (by omega)
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [proof,hreg,eventually_all.mpr test,eventually_all.mpr flat,eventually_all.mpr residual,
    SmallFactor.four p.ρ p.L p.G n] with ε hε hc ht hf hres ha
  obtain ⟨T,U,τ,a,x,d,I,Z,H,plans,sol⟩ := hε
  refine ⟨T,U,τ,a,x,d,I,Z,H,ha,fun i => plans i n hn (A i) (hA i),fun ξ loc sz div => ?_⟩
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hg,t,g,hs,hw,hr,hc₀⟩ := hall i
  have result (b : Box) (fit : Fits ε (τ i) p.δ b) (hχ : b.χ = cutoff p.δ) :
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
        (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) b u w ∧
      b.On (fun y => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) y).2.2‖ ≤ (C₀ i+1)*ε^2) := by
    have c := hc₀ b fit
    have hm := (ht i).apply (hA i) H g hg hN hq ⟨S,hc⟩ (hf i) p.width fit c.toCell
    obtain ⟨hu,hv⟩ := bounds i fit hχ c.energy.top (hm.slices (by omega))
    have hs₁ := (ht i).applyResidual₂_le (hres i) h₁₃ H g hg hN hq ⟨S,hc⟩
      (hf i) p.width fit c.toCell
    refine ⟨⟨c,hm,hu,hv,fun l => ?_⟩,hs₁⟩
    obtain ⟨ψ,hψ,hv,hi⟩ := c.full hχ n hn _ (hA i) l _ (hm.edge (by omega) p.δ)
    exact ⟨ψ,hψ,hv,hi hm.interior⟩
  exact ⟨w,hg,t,g,hs,hw,hr,result _ (box_fits H.time.pos _ p.label) rfl,result⟩

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.higher_residual_squared
