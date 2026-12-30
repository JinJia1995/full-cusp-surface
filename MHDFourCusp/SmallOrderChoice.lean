import MHDFourCusp.SmallOrderData

/-!
# Selecting the order before the Cauchy regularity and the error exponent

The comparison in physical coordinates has to control more derivatives
than the pressure estimate uses. Its precision must also improve with
the number of derivatives. To avoid a circular choice we keep the plane
geometry from one reference construction, then change only the regular
comparison. All constants used in the order test are fixed in between.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.Linearized MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.CartesianEnergy (Localized SmallData)
open MHD.PressureWord

open MHD.PressureWord.SmallCoefficient (Low)

namespace OrderChoice

theorem compression (hρ : 0 < ρ) (hL : 0 < L) :
    ∃ (A B K : Family → ℝ), (∀ i, 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {N q D r R ζ F p P C T U τ a x d ξ u i}
      {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d →
      EntranceStrip N q ρ (ξ := ξ) u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      StrongCompression i τ ρ L (A i) (B i) u (actualChart u w ρ t) ∧
      Rates ε ρ (K i) τ i (actualChart u w ρ t) := by
  choose A B hA hB hTube using fun i => entrance_tube i hL ρ
  choose δ M hc using ClockVariation.uniform
  let K := fun i => ClockVariation.constant i L ρ (M i)
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, ClockVariation.allowance i L ρ * ε^2 + L * ε < δ i ∧
      K i * ε < i.k/2 := by
    refine eventually_all.mpr fun i => Filter.Eventually.and ?_ ?_
    · exact ((continuousAt_const.mul (continuousAt_id.pow 2)).add
        (continuousAt_const.mul continuousAt_id)).eventually_lt continuousAt_const
          (by simpa using (hc i).radius)
    exact (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos i.k_pos)

  refine ⟨A,B,K,fun i => ⟨hA i,hB i,constant_pos i hL hρ (hc i).pos⟩,?_⟩
  filter_upwards [small_tube hρ,Terminal.Reading.narrow hρ L,
    eventually_nhdsWithin_of_eventually_nhds small] with ε ht hn hs
  intro N q D r R ζ F p P C T U τ a x d ξ u i w t h g hw
  suffices v : StrongCompression i τ ρ L (A i) (B i) u (actualChart u w ρ t) from
    ⟨v,rates (hc i) (hs i).1 (hs i).2 h g hw v⟩
  refine ⟨rfl,fun _ => Terminal.Reading.smooth h g hw hn,
    fun _ => Terminal.Reading.chosen_periodic h g hw hn,?_,?_,h.time.last i,?_⟩
  · intro s hs y l hl
    have h₁ := g.graph_mem hs hl y
    have h₂ := g.shape hw h.threshold h.gain hs hl y
    exact ⟨h₁.1,h₁.2,(g.at_level hs hl y).2.2.1,h₂.1,h₂.2,
      g.signed hs hl y,h.profile g hw hs hl y⟩
  · intro s hs y l e
    have hm := Terminal.Reading.chosen h g hw hs y
    have hl := inner_label hρ hm.1
    exact ⟨hm,fun _ hv => (Terminal.Reading.unique h g hw hn hs y).unique hv hm,
      Terminal.Reading.interior_peak h g hw hn hs hm,(Terminal.Reading.stationary h g hw hn hs hl y).mpr hm,
      Terminal.Reading.curvature h g hw hn hs hm,hTube i h g hw ht s hs y l hm,h.peak g hw hs y hm⟩
  · intro y
    exact h.peak_last g hw y (Terminal.Reading.chosen h g hw (h.time.last i) y)


/-- These quantities are chosen without knowing how many Cartesian
derivatives or how much precision will be requested at entrance. -/
structure Setup where
  D : ℝ
  r : ℝ
  R : ℝ
  ρ : ℝ
  δ : ℝ
  L : ℝ
  ζ : ℝ
  C : Family → ℝ
  A : Family → ℝ
  B : Family → ℝ
  K : Family → ℝ
  κ : Family → ℝ
  H : Family → ℝ
  M : Family → ℝ
  V : Family → ℝ
  G : Family → ℝ
  O : Family → ℝ
  J : ℝ
  n₀ : ℕ
  pos : 0 < D
  radius : 0 < r
  size : R ∈ Ioo (0:ℝ) (1/2)
  range : ρ ∈ Ioo (0:ℝ) (R/4)
  label : 0 < δ
  width : δ ≤ ρ/4
  cost : 0 < L
  tolerance : 0 < ζ
  one : 1 ≤ J
  constants : ∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i ∧
    0 < M i ∧ 0 < V i ∧ 0 < G i
  spectral : ∀ i, LowRadius i (κ i) (H i)
  order : ∀ i, FixedOrder i (κ i) (stateBound i ρ L (κ i) (M i) + 1) J (O i) n₀

variable (p : Setup)

abbrev Setup.cell (N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (τ a x : Family → ℝ) (d : Development (planeProblem ε)) :=
  FourEntrances N q ε p.D p.r p.R p.ρ p.L p.ζ F p₀ P p.C T U τ a x d

/-- The class of data is kept explicit throughout the estimates. The
required smallness, divergence constraint, plane comparison and four
charts are identical for each class. -/
def Setup.evaluated_for (dataSet : (PressureEnergy.Space → State) → Prop) (N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (τ a x : Family → ℝ) (d : Development (planeProblem ε)) (Y Z : Family → ℝ) :=
  p.cell N q ε F p₀ P T U τ a x d ∧
  (∀ i, ∀ n ≥ p.n₀, ∀ S ≥ (1:ℝ), Nonempty (LocalPlan i ε p.ρ p.δ p.L (p.κ i) (p.M i)
    (p.V i) (p.G i) (Y i) (Z i) S n (p.O i*ε))) ∧
  ∀ ξ, dataSet ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
  ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
    ∀ i, ∃ w : Reference ε 1 p.R U τ a x i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i w ∧
      ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
        let f := actualChart u w p.ρ t
        EntranceStrip N q p.ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
        StrongCompression i τ p.ρ p.L (p.A i) (p.B i) u f ∧ Rates ε p.ρ (p.K i) τ i f ∧
        ∀ b, Fits ε (τ i) p.δ b → FixedCell q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i)
          (p.H i) (p.V i) (p.G i) (Y i) (Z i) p.J (p.O i) p.n₀ b u w

def Setup.evaluated (N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (τ a x : Family → ℝ) (d : Development (planeProblem ε)) (Y Z : Family → ℝ) :=
  p.evaluated_for Localized N q ε F p₀ P T U τ a x d Y Z

def Setup.realized_for (dataSet : (PressureEnergy.Space → State) → Prop) :=
  ∀ N ≥ 6, ∀ q ≥ 260, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d Y Z, p.evaluated_for dataSet N q ε F p₀ P T U τ a x d Y Z

def Setup.realized := p.realized_for Localized

set_option maxHeartbeats 1300000 in
theorem choose_setup : ∃ p : Setup, p.realized := by
  obtain ⟨D,r,R,ρ,L,ζ,F₀,k₀,P₀,C,hD,hr,hR,hρ,hL,hζ,_,_,hC,base⟩ :=
    four_entrances (N := 6) (q := 260) (by decide) (by decide)
  obtain ⟨A,B,K,hK,compr⟩ := compression hρ.1 hL
  obtain ⟨δ,hd,hw,hconditions⟩ := choose_radius hρ.1 hL K
  choose κ H hκ using low_radius
  choose η M ha using reading
  obtain ⟨S,T₀,hctrl⟩ := Regional.controlled
  choose V G hv hg hs using fun i => sizes i ρ L T₀
  obtain ⟨J,hJ,hjets⟩ := small_jet_cells ρ L
  obtain ⟨O,n₀,ho⟩ := four_orders hκ (fun i => stateBound i ρ L (κ i) (M i) + 1) hJ
  let p : Setup := ⟨D,r,R,ρ,δ,L,ζ,C,A,B,K,κ,H,M,V,G,O,J,n₀,hD,hr,hR,hρ,hd,hw,hL,hζ,hJ,
    fun i => ⟨hC i,(hK i).1,(hK i).2.1,(hK i).2.2,(ha i).cost,hv i,hg i⟩,hκ,ho⟩
  refine ⟨p,fun N hN q hq => ?_⟩
  obtain ⟨F,k,P,hF,hP,hstable⟩ := CartesianEnergy.stable_regular_uniform hN (q := q) (by omega) hr
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [base,hstable,compr,hconditions,hctrl,hjets,eventually_all.mpr hs,
    eventually_all.mpr (fun i => eventually_small ρ L (hκ i).pos (ha i)),
    eventually_all.mpr (fun i => thin i ρ L hd)] with ε old stable hc hcell hreg hj hsize hsmall hthin
  obtain ⟨T,U,τ,a,x,d,h₀⟩ := old
  have h : FourEntrances N q ε D r R ρ L ζ F k P C T U τ a x d :=
    ⟨⟨h₀.ready,h₀.plane,h₀.flat,stable h₀.ready,h₀.charts⟩,hN,by omega,h₀.time,h₀.threshold,hζ⟩
  choose Y Z cmp using fun i =>
    ((hκ i).toRadius.region h.time.pos (stateBound i ρ L (κ i) (M i))).2.2
  refine ⟨T,U,τ,a,x,d,Y,Z,h,?_,fun ξ loc sz div => ?_⟩
  · intro i n hn W hW
    have hn' : n₀ ≤ n := hn
    exact local_plans (hκ i) h.time.pos hd (hv i) (cmp i) (G i)
      (mul_pos (ho i).pos h.time.pos).le ((ho i).scaled h.time.pos hn')
      ((ho i).low n hn') (le_trans (by decide : 16 ≤ 32) ((ho i).size.trans hn')) hW
  obtain ⟨u,arr,hall⟩ := h.simultaneous loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hw',t,g,ht,_⟩ := hall i
  obtain ⟨hv',hk⟩ := hc h g hw'
  refine ⟨w,hw',t,g,ht,hv',hk,fun b fit => ?_⟩
  have m := make_cell h g hw' (ha i) (hκ i).toRadius (hsmall i) hw fit
    (tube_bounds (hcell i) fit hv' hk)
  have e := (hsize i).energy h g hw' hq ⟨S,hreg⟩ (hsmall i).flat (hκ i) hd hw fit m
  obtain ⟨he,hb⟩ := ends h g hw' (hthin i) hd hw hv' fit
  have jet := hj.on_cell h g hw' hq hw fit m
  have cc := (ho i).restrict.reached h.time.pos h.time.small rfl e.top jet
  exact (ho i).cell (hκ i) h g hw' hw fit hd (cmp i)
    ⟨m,e,he,hb,(ho i).restrict.estimates (hκ i).toRadius h.time.pos (cmp i) e cc⟩ jet

end OrderChoice

end MHDFourCusp.Terminal.EntranceCell
end
