import MHDFourCusp.EntranceEstimateResult

/-!
# The four energy estimates from one Cauchy datum

The common radius, state range and first-order bounds are fixed before
the amplitude. At a given amplitude the order thresholds and the
coefficient tests are fixed before the perturbation. The last two
fields of EstimatesFor distinguish the numerical bootstrap from
finiteness on a single compact cell.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}


open MHD.CartesianEnergy (Localized SmallData Arrival)

theorem estimates_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H M V G : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, 0 < M i ∧ 0 < V i ∧ 0 < G i) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∃ (Y Z C₀ : Family → ℝ) (n₀ : Family → ℕ),
        (∀ i, Orders i ε (κ i) (stateBound i ρ L (κ i) (M i)) (V i)
          (Y i) (Z i) (C₀ i) (n₀ i)) ∧
        (∀ i, ∀ n ≥ max 16 (n₀ i), ∀ S ≥ (1:ℝ),
          Nonempty (Plan i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) S n)) ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            let f := actualChart u w ρ t
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u f ∧
            Rates ε ρ (K i) τ i f ∧
            Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i)
              (box ε (τ i) hd) u w ∧
            EstimatesFor i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) (n₀ i)
              (box ε (τ i) hd) (chart u w ρ) ∧
            ∀ b, Fits ε (τ i) δ b →
              Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i) b u w ∧
              (b.χ = cutoff δ → EstimatesFor i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) (n₀ i)
                b (chart u w ρ)) := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,hh⟩ :=
    uniform_from_data hN hq
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,?_⟩
  filter_upwards [hh] with ε hε
  obtain ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,sol⟩ := hε
  refine ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,fun i n hn S hS =>
    plans (hκ i) h.time.pos hd (hM i).2.1 (ho i) (G i) hn hS,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,all⟩ := sol ξ loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hg,t,g,sign,strong,rates,m,others⟩ := all i
  refine ⟨w,hg,t,g,sign,strong,rates,m,?_,fun b hb =>
    ⟨others b hb,fun hχ => incoming_estimates h g hg hw hb hd hχ (others b hb)⟩⟩
  exact incoming_estimates h g hg hw (box_fits h.time.pos _ hd) hd rfl m


end MHDFourCusp.Terminal.EntranceCell
end
