import MHDFourCusp.SmallOrders
import MHDFourCusp.SmallPlan
import MHDFourCusp.LowerMatrixContinuation

/-!
# A fixed differentiation order from the Cauchy data

We choose a single integer for the four families and all small amplitudes.
The compact set used to choose this order has one unit of spare radius for
later regular continuations. The comparison constants and the bounds on
the products and on the collar still enter the estimated right hand side.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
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

variable {E A H M K G Y Z D₁ Λ O : ℝ} {n m n₀ : ℕ} {B : Box}

theorem FixedOrder.restrict (o : FixedOrder i κ (E+1) D₁ Λ n₀) :
    FixedOrder i κ E D₁ Λ n₀ := by
  refine ⟨o.pos,o.size,o.high,o.low,?_⟩
  intro ε b f v X he hu hf ht hj
  exact o.coefficient he hu hf
    ⟨ht.toStrip,ht.rate,ht.close,fun s hs z hz =>
      (ht.bounded s hs z hz).trans (le_add_of_nonneg_right zero_le_one),
      ht.derivative,ht.upper,ht.falls,ht.narrow⟩ hj

/-- The two estimates use the same multiplier. On prefixes with no
prescribed cutoff only the unmodified energy estimate is asserted. -/
structure FixedCell (q : ℕ) (ρ δ L κ M K H A G Y Z D₁ Λ : ℝ) (n₀ : ℕ)
    (B : Box) (u : Development (perturbedProblem ε ξ)) (w : Reference ε 1 R U τ a x i) : Prop
    extends Incoming q ρ δ L κ M K H A G Y Z n₀ B u w where
  jet : B.On (fun z => Low (chart u w ρ) z ε D₁)
  coefficient : Top.ControlledOn B (chart u w ρ) (Λ*ε)
  full : B.χ = cutoff δ → ∀ n ≥ n₀, ∀ S ≥ (1:ℝ),
    ∀ p : LocalPlan i ε ρ δ L κ M A G Y Z S n (Λ*ε),
    ∀ F, Edge B (chart u w ρ) δ n F →
      ∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B (chart u w ρ) ψ F ∧
        (Interior B (chart u w ρ) n S →
          Closing.SpaceTime B (chart u w ρ) ψ p.height (fraction i*ε) (fraction i*ε) n
            (p.price (p.floor*ε^4) p.height) (p.boundary B F))

theorem FixedOrder.cell (o : FixedOrder i κ (stateBound i ρ L κ M + 1) D₁ Λ n₀)
    (hr : LowRadius i κ H) (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ)
    (cmp : StripNorm.UniformTest (symbols (branch i ε)) Top.form
      (rangeSet κ (stateBound i ρ L κ M)) Y Z)
    (c : Incoming q ρ δ L κ M K H A G Y Z m B u w)
    (hj : B.On (fun z => Low (chart u w ρ) z ε D₁)) :
    FixedCell q ρ δ L κ M K H A G Y Z D₁ Λ n₀ B u w := by
  have hc := o.restrict.reached h.time.pos h.time.small rfl c.energy.top hj
  have ht : Incoming q ρ δ L κ M K H A G Y Z n₀ B u w :=
    ⟨c.toCell,c.energy,c.ends,c.curvature,
      o.restrict.estimates hr.toRadius h.time.pos cmp c.energy hc⟩
  exact ⟨ht,hj,hc,fun hχ _ _ _ _ p _ ha => p.estimates h g hg hd hf hδ hχ ht hc ha⟩

/-- The normal multiplier and the top derivative estimate can be used on
the same regular extension. Neither test takes a lower spacing cutoff. -/
def PrefixEnergy (i : Family) (ε κ E A D₂ Λ : ℝ) (n₀ : ℕ) (B : Box)
    (f : PressureRows.Chart) :=
  ∀ (b : Box) (g : PressureRows.Chart) (v : ℝ → ℝ), g.e = branch i ε →
    MatchesFace B f b g → Top.Tube b g v rest κ E A (fraction i * ε) →
    Second b g D₂ → Top.ControlledOn b g (Λ*ε) ∧
    ∀ n ≥ n₀, ∀ s ∈ Ico b.start b.stop, ∃ d,
      HasDerivWithinAt (Top.total b g n) d (Ici s) s ∧
      d + (2*(fraction i*ε)/μ b g s) * Top.total b g n s ≤ Top.costs b g n s

theorem FixedOrder.prefix {D₂ I : ℝ} {f : PressureRows.Chart}
    (o : FixedOrder i κ E D₁ Λ n₀) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 < D₂)
    (hs : 2 * max A D₂ * ε^48 ≤ 1) (hp : PressureTrace i B f ε E I)
    (hj : B.On (fun z => Low f z ε D₁)) :
    PrefixEnergy i ε κ E A D₂ Λ n₀ B f := by
  intro b g v hg hm ht hd
  have hc := o.continuation (SmallJetFace.of_box hj) hp hm he hu hg ht hd hD hs
  exact ⟨hc,fun _ hn _ hx => ht.absorption_on hc (mul_pos o.pos he).le (o.scaled he hn) hx⟩

theorem fixed_order_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) (A₁ A₂ Λ : Family → ℝ)
    (ha : ∀ i, 0 < A₂ i) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H M V G O : Family → ℝ)
      (D₁ : ℝ) (n₀ : ℕ)
      (k : ∀ i, NormalCosts i ρ L (κ i) (M i) (Λ i))
      (p : ∀ i, PrefixCosts i (κ i) (stateBound i ρ L (κ i) (M i) + 1)
        (max (A₁ i) ((k i).A + 1)) (A₂ i) (k i).D₁ (Λ i)),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, 0 < M i ∧ 0 < V i ∧ 0 < G i) ∧
      1 ≤ D₁ ∧ 32 ≤ n₀ ∧
      (∀ i, FixedOrder i (κ i) (stateBound i ρ L (κ i) (M i) + 1) D₁ (O i) n₀) ∧
      (∀ i, 0 < (k i).A ∧ 0 < (k i).G ∧ 0 < (k i).D₁) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∃ (v ψ : Family → ℝ → ℝ) (Y Z : Family → ℝ),
        (∀ i, ∀ n ≥ n₀, ∀ S ≥ (1:ℝ), Nonempty (LocalPlan i ε ρ δ L (κ i) (M i)
          (V i) (G i) (Y i) (Z i) S n (O i*ε))) ∧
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
            FixedCell q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) D₁ (O i) n₀ b u w ∧
            (k i).Certified (v i) b (chart u w ρ) ε ∧
            PressureTrace i b (chart u w ρ) ε (stateBound i ρ L (κ i) (M i) + 1) (k i).D₁ ∧
            (p i).Continuations ε (ψ i) b (chart u w ρ) ∧
            PrefixEnergy i ε (κ i) (stateBound i ρ L (κ i) (M i) + 1)
              (max (A₁ i) ((k i).A + 1)) (A₂ i) (O i) n₀ b (chart u w ρ) ∧
            ∀ b', Fits ε (τ i) δ b' →
              FixedCell q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) D₁ (O i) n₀ b' u w := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,k,hD,hr,hR,hρ,hL,hζ,hF,hP,
    hC,hκ,hM,hk,hw,hd,hh⟩ := normal_from_data hN hq Λ
  let p := fun i => Classical.choice (prefix_costs (hκ i) (stateBound i ρ L (κ i) (M i) + 1)
    (max (A₁ i) ((k i).A + 1)) (A₂ i) (k i).D₁ (Λ i))
  obtain ⟨D₁,h₁,hjets⟩ := small_jet_cells ρ L
  obtain ⟨O,n₀,ho⟩ := four_orders hκ (fun i => stateBound i ρ L (κ i) (M i) + 1) h₁
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,O,D₁,n₀,k,p,hD,hr,hR,hρ,hL,hζ,hF,hP,
    hC,hκ,hM,h₁,(ho .leftFast).size,ho,hk,hw,hd,?_⟩
  filter_upwards [hh,eventually_all.mpr (fun i => tiny_shift i L ρ),
    eventually_all.mpr (fun i => (p i).continuation (hκ i) (ha i)),hjets,
    eventually_all.mpr (fun i => eventually_small_jet_change
      (max (max (A₁ i) ((k i).A + 1)) (A₂ i)))] with ε he hs hp hj hstep
  obtain ⟨T,U,τ,a,x,d,h,Y,Z,C₀,m,v,hold,hv,hu⟩ := he
  choose ψ hψ hp' using hp
  refine ⟨T,U,τ,a,x,d,h,v,ψ,Y,Z,?_,fun i => ⟨hv i,hψ i⟩,fun ξ loc sz div => ?_⟩
  · intro i n hn S hS
    exact local_plans (hκ i) h.time.pos hd (hM i).2.1 (hold i).comparison (G i)
      (mul_pos (ho i).pos h.time.pos).le ((ho i).scaled h.time.pos hn)
      ((ho i).low n hn) (le_trans (by decide : 16 ≤ 32) ((ho i).size.trans hn)) hS
  obtain ⟨u,hu',hf⟩ := hu ξ loc sz div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hgap,t,g,ht,hv',hk',hb,others⟩ := hf i
  have hi := hb.2.trace h g hgap hw (box_fits h.time.pos _ hd) (hs i) hb.1.toCell
  have make (b : Box) (fit : Fits ε (τ i) δ b) :=
    (ho i).cell (hκ i) h g hgap hw fit hd (hold i).comparison (others b fit).1
      (hj.on_cell h g hgap hq hw fit (others b fit).1.toCell)
  have first := make _ (box_fits h.time.pos _ hd)
  exact ⟨w,hgap,t,g,ht,hv',hk',first,hb.2,hi,hp' i _ _ hi,
    (ho i).prefix h.time.pos h.time.small (ha i) (hstep i) hi first.jet,make⟩

end MHDFourCusp.Terminal.EntranceCell
end
