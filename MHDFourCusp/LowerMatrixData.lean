import MHDFourCusp.LowerMatrixSelection
import MHDFourCusp.EntranceCell

/-!
# The normal matrix error from one set of Cauchy data

For each family we prescribe Λ, the additional central coercivity
needed by the other errors. All constants in the normal matrix
bound are chosen before ε, and the four multiplier primitives before
the Cauchy perturbation. One development then realizes all four
estimates on every admissible prefix of the incoming cells.

The estimate is pointwise for every differentiated word. Neither
the order test for the full hierarchy nor the result here claims
continuation beyond these cells.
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

open MHD.CartesianEnergy (Localized SmallData)

def NormalCosts.CellBounds (k : NormalCosts i ρ L κ M Λ) (v : ℝ → ℝ)
    (q : ℕ) (δ K H V G Y₀ Z₀ : ℝ) (n₀ : ℕ) (b : Box)
    (u : Development (perturbedProblem ε ξ)) (w : Reference ε 1 R U τ a x i) : Prop :=
  Incoming q ρ δ L κ M K H V G Y₀ Z₀ n₀ b u w ∧ k.Certified v b (chart u w ρ) ε

theorem normal_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) (Λ : Family → ℝ) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H M V G : Family → ℝ)
      (k : ∀ i, NormalCosts i ρ L (κ i) (M i) (Λ i)),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, 0 < M i ∧ 0 < V i ∧ 0 < G i) ∧
      (∀ i, 0 < (k i).A ∧ 0 < (k i).G ∧ 0 < (k i).D₁) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∃ (Y Z C₀ : Family → ℝ) (n₀ : Family → ℕ) (v : Family → ℝ → ℝ),
        (∀ i, Orders i ε (κ i) (stateBound i ρ L (κ i) (M i)) (V i)
          (Y i) (Z i) (C₀ i) (n₀ i)) ∧
        (∀ i, LowerMatrix.Profile (v i) ((k i).Δ*ε^2)) ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            let f := actualChart u w ρ t
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u f ∧ Rates ε ρ (K i) τ i f ∧
            (k i).CellBounds (v i) q δ (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i)
              (box ε (τ i) hd) u w ∧
            ∀ b, Fits ε (τ i) δ b →
              (k i).CellBounds (v i) q δ (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i) b u w := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,hh⟩ :=
    uniform_from_data hN hq
  obtain ⟨S,T₀,hctrl⟩ := Regional.controlled
  choose k hA hG h₁ hs using fun i => choose_normal (hκ i) ρ L T₀ (M i) (Λ i)
  have flat (i : Family) : ∀ᶠ ε in 𝓝[>] (0:ℝ), L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,k,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,
    fun i => ⟨hA i,hG i,h₁ i⟩,hw,hd,?_⟩
  filter_upwards [hh,hctrl,eventually_all.mpr hs,eventually_all.mpr flat] with ε he hc htest hflat
  obtain ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,hu⟩ := he
  choose v hv using fun i => (k i).profile h.time.pos
  refine ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,v,ho,hv,fun ξ loc sz div => ?_⟩
  obtain ⟨u,hu',hf⟩ := hu ξ loc sz div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hgap,t,g,ht,hv',hk,_,hb⟩ := hf i
  have result (b : Box) (fit : Fits ε (τ i) δ b) :
      (k i).CellBounds (v i) q δ (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i) b u w :=
    ⟨hb b fit,(k i).certify (htest i) h g hgap hq ⟨S,hc⟩ (hflat i) (hκ i)
      (hM i).1 hd hw fit (hb b fit).toCell (hv i)⟩
  exact ⟨w,hgap,t,g,ht,hv',hk,result _ (box_fits h.time.pos _ hd),result⟩

end MHDFourCusp.Terminal.EntranceCell
end
