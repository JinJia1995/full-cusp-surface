import MHDFourCusp.EntranceCellEnergy

/-!
# Four regular pressure cells and their energy inequalities

Start with a single localized perturbation. At each site the time
interval has length ε⁵⁰/8, the pressure half-width is δ and the
two transverse periods are 2π. The constants κ, H, M and δ are
chosen before the amplitude and perturbation.

The energy inequalities retain the signed remainder or source
squares as appropriate. No bound here is an extension theorem past
the upper time slice.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.CartesianEnergy (Localized SmallData)

variable {η M H K : ℝ} {B : Box}

structure Conclusion (q : ℕ) (ρ δ L κ M K H : ℝ) (B : Box)
    (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) : Prop extends Cell q ρ L κ M K B u w where
  energy : ∃ E A G : ℝ, 0 < E ∧ 0 < A ∧ 0 < G ∧
    Energy B (chart u w ρ) δ κ (fraction i * ε) H E A G
  fixed : 54 ≤ q → ∃ A G : ℝ, 0 < A ∧ 0 < G ∧
    Energy B (chart u w ρ) δ κ (fraction i * ε) H (stateBound i ρ L κ M) A G

theorem from_data (hN : 6 ≤ N) (hq : 28 ≤ q) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H η M : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, Reading i (η i) (M i)) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      (∀ i, Small i ε ρ L (κ i) (η i) (M i)) ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            let f := actualChart u w ρ t
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u f ∧
            Rates ε ρ (K i) τ i f ∧
            Conclusion q ρ δ L (κ i) (M i) (K i) (H i) (box ε (τ i) hd) u w ∧
            ∀ b, Fits ε (τ i) δ b →
              Conclusion q ρ δ L (κ i) (M i) (K i) (H i) b u w := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hw,hd,hh⟩ :=
    cells_from_data hN hq
  choose κ H hκ using low_radius
  choose η M ha using reading
  have hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, Small i ε ρ L (κ i) (η i) (M i) :=
    eventually_all.mpr fun i => eventually_small ρ L (hκ i).pos (ha i)
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,η,M,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,ha,hw,hd,?_⟩
  filter_upwards [hh,hs] with ε he hc
  obtain ⟨T,U,τ,a,x,d,h,hu⟩ := he
  refine ⟨T,U,τ,a,x,d,h,hc,fun ξ loc size div => ?_⟩
  obtain ⟨u,hu',hf⟩ := hu ξ loc size div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hg,t,g,ht,hv,hk,_,hb⟩ := hf i
  have result (b : Box) (fit : Fits ε (τ i) δ b) :
      Conclusion q ρ δ L (κ i) (M i) (K i) (H i) b u w := by
    have c := make_cell h g hg (ha i) (hκ i).toRadius (hc i) hw fit (hb b fit)
    exact ⟨c,c.energy (hκ i) hd fit,c.fixed (hκ i) hd fit⟩
  exact ⟨w,hg,t,g,ht,hv,hk,result _ (box_fits h.time.pos _ hd),result⟩

end MHDFourCusp.Terminal.EntranceCell
end
