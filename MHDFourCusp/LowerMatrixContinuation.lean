import MHDFourCusp.LowerMatrixAgreement
import MHDFourCusp.LowerMatrixData

/-!
# The four entrance traces and the normal estimate on longer regular cells

The entrance estimates are obtained from one perturbed Cauchy
datum. The subsequent bound applies to every matching regular
prefix satisfying the stated unscaled tube and second derivative
bounds. It does not assume a positive lower bound for the spacing.
The assertion does not construct a continuation.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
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

variable {E D₁ : ℝ}

open MHD.PressureWord.LowerMatrix
variable {f : PressureRows.Chart} {v : ℝ → ℝ} {D₂ c : ℝ}

open MHD.CartesianEnergy (Localized SmallData)

theorem prefix_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) (A₁ A₂ Λ : Family → ℝ)
    (ha : ∀ i, 0 < A₂ i) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H M : Family → ℝ)
      (k : ∀ i, NormalCosts i ρ L (κ i) (M i) (Λ i))
      (p : ∀ i, PrefixCosts i (κ i) (stateBound i ρ L (κ i) (M i) + 1)
        (max (A₁ i) ((k i).A + 1)) (A₂ i) (k i).D₁ (Λ i)),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, 0 < M i) ∧
      (∀ i, 0 < (k i).A ∧ 0 < (k i).G ∧ 0 < (k i).D₁) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∃ v ψ : Family → ℝ → ℝ,
        (∀ i, LowerMatrix.Profile (v i) ((k i).Δ*ε^2) ∧
              LowerMatrix.Profile (ψ i) ((p i).Δ*ε^2)) ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            let f := actualChart u w ρ t
            let b := box ε (τ i) hd
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u f ∧ Rates ε ρ (K i) τ i f ∧
            Cell q ρ L (κ i) (M i) (K i) b u w ∧
            (k i).Certified (v i) b (chart u w ρ) ε ∧
            PressureTrace i b (chart u w ρ) ε (stateBound i ρ L (κ i) (M i) + 1) (k i).D₁ ∧
            (p i).Continuations ε (ψ i) b (chart u w ρ) := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,k,hD,hr,hR,hρ,hL,hζ,hF,hP,
    hC,hκ,hM,hk,hw,hd,hh⟩ := normal_from_data hN hq Λ
  let p := fun i => Classical.choice (prefix_costs (hκ i) (stateBound i ρ L (κ i) (M i) + 1)
    (max (A₁ i) ((k i).A + 1)) (A₂ i) (k i).D₁ (Λ i))
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,k,p,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,
    fun i => (hM i).1,hk,hw,hd,?_⟩
  filter_upwards [hh,eventually_all.mpr (fun i => tiny_shift i L ρ),
    eventually_all.mpr (fun i => (p i).continuation (hκ i) (ha i))] with ε he hs hp
  obtain ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,v,_,hv,hu⟩ := he
  choose ψ hψ hp' using hp
  refine ⟨T,U,τ,a,x,d,h,v,ψ,fun i => ⟨hv i,hψ i⟩,fun ξ loc sz div => ?_⟩
  obtain ⟨u,hu',hf⟩ := hu ξ loc sz div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hgap,t,g,ht,hv',hk',hb,_⟩ := hf i
  have hi := hb.2.trace h g hgap hw (box_fits h.time.pos _ hd) (hs i) hb.1.toCell
  exact ⟨w,hgap,t,g,ht,hv',hk',hb.1.toCell,hb.2,hi,hp' i _ _ hi⟩

end MHDFourCusp.Terminal.EntranceCell
end
