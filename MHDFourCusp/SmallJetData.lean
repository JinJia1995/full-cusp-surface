import MHDFourCusp.SmallJetTransport
import MHDFourCusp.EntranceCell

/-!
# Small first derivatives from a common Cauchy datum

We first remove the auxiliary constant from the plane comparison.
The resulting estimate tests any of the four entrance cells. We
then apply it to the development obtained from a single localized,
divergence-free perturbation. The constant is chosen before the
amplitude and works on every admissible prefix of each cell.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival Localized SmallData perturbedProblem)
open MHD.PressureEnergy (Box)
open MHD.PressureWord.SmallCoefficient (Low)
open ClockVariation

variable {ε D r R ρ L F ζ δ κ D₁ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M K : ℝ} {B : Box}

structure SmallJetCells (ρ L ε D₁ : ℝ) : Prop where
  large : 1 ≤ D₁
  flat : ∀ i, L*ε < (fixedSelection i).r
  tested : ∃ S E, Regional.Control ε S E ∧ ∀ i, SmallJets i ρ L E ε D₁

theorem small_jet_cells (ρ L : ℝ) :
    ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), SmallJetCells ρ L ε D₁ := by
  obtain ⟨S,E,hctrl⟩ := Regional.controlled
  obtain ⟨D₁,hD,hh⟩ := four_small_jets ρ L E
  have hf (i : Family) : ∀ᶠ ε in 𝓝[>] (0:ℝ), L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨D₁,hD,?_⟩
  filter_upwards [hh,hctrl,eventually_all.mpr hf] with ε he hc hflat
  exact ⟨hD,hflat,S,E,hc,he⟩

theorem SmallJetCells.on_cell (hs : SmallJetCells ρ L ε D₁)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B)
    (c : Cell q ρ L κ M K B u w) :
    B.On (fun z => Low (chart u w ρ) z ε D₁) := by
  obtain ⟨S,_,hc,hh⟩ := hs.tested
  exact (hh i).on_cell h g hg hq ⟨S,hc⟩ (hs.flat i) hw hf c

theorem small_jet_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) :
    ∃ (D r R ρ δ L ζ F D₁ : ℝ) (p₀ P : ℕ) (C κ M K : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ 1 ≤ D₁ ∧
      (∀ i, 0 < C i ∧ 0 < κ i ∧ 0 < M i ∧ 0 < K i) ∧ δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            EntranceStrip N q ρ u d w t ∧
            SmallJetFace (box ε (τ i) hd) (chart u w ρ) ε D₁ ∧
            ∀ b, Fits ε (τ i) δ b → Cell q ρ L (κ i) (M i) (K i) b u w ∧
              b.On (fun z => Low (chart u w ρ) z ε D₁) := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,hh⟩ :=
    uniform_from_data hN hq
  obtain ⟨D₁,h₁,hjet⟩ := small_jet_cells ρ L
  refine ⟨D,r,R,ρ,δ,L,ζ,F,D₁,p₀,P,C,κ,M,K,hD,hr,hR,hρ,hL,hζ,hF,hP,h₁,
    fun i => ⟨(hC i).1,(hκ i).pos,(hM i).1,(hC i).2.2.2⟩,hw,hd,?_⟩
  filter_upwards [hh,hjet] with ε he hj
  obtain ⟨T,U,τ,a,x,d,h,_,_,_,_,_,hu⟩ := he
  refine ⟨T,U,τ,a,x,d,h,fun ξ loc sz div => ?_⟩
  obtain ⟨u,hu',hf⟩ := hu ξ loc sz div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hgap,t,g,_,_,_,_,hb⟩ := hf i
  have ht (b : Box) (fit : Fits ε (τ i) δ b) :=
    hj.on_cell h g hgap hq hw fit (hb b fit).toCell
  exact ⟨w,hgap,t,g,SmallJetFace.of_box (ht _ (box_fits h.time.pos _ hd)),
    fun b fit => ⟨(hb b fit).toCell,ht b fit⟩⟩

end MHDFourCusp.Terminal.EntranceCell
end
