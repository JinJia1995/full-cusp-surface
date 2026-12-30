import MHDFourCusp.EntranceCellUniform
import MHDFourCusp.EntranceCellSigns

/-!
# Pressure energy estimates from a single localized Cauchy perturbation

The four cells have common pressure radius δ and transverse periods
2π. On each cell the solution and its first derivatives in pressure
coordinates have bounds chosen independently of the amplitude,
the perturbation and the time prefix. The longitudinal curvature
lies between half and twice its reference value on every fibre.
The bound on all first derivatives uses the larger entrance
gain 260. The lower gain 28 suffices for finite bounds on one cell
in EntranceCell.from_data.

The spectral tests, energy comparison and differentiation threshold
can be fixed before choosing the perturbation. They may depend on ε.
The energy estimates keep the remaining source and boundary terms.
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
open MHD.PressureWord

/-- The constants required for energy comparison and the order test.
All are chosen before the perturbed solution. -/
structure Orders (i : Family) (ε κ E A Y Z C : ℝ) (n₀ : ℕ) : Prop where
  comparison : StripNorm.UniformTest (symbols (branch i ε)) Top.form (rangeSet κ E) Y Z
  pos : 0 < C
  coefficient : Top.Controlled (branch i ε) rest κ E A C
  high : ∀ n ≥ n₀, Top.Large n C (fraction i * ε)
  low : ∀ n ≥ n₀, 2 ≤ 9/10 * (n:ℝ) - 6/5 * Weights.s₀ 3

variable {E A H M K G Y₀ Z₀ C₀ : ℝ} {n₀ : ℕ} {b₀ : Box}

theorem orders (hr : Radius i κ H) (he : 0 < ε) (E : ℝ) (hA : 0 < A) :
    ∃ Y Z C n₀, Orders i ε κ E A Y Z C n₀ := by
  obtain ⟨_,_,Y,Z,hT⟩ := hr.region he E
  obtain ⟨C,hC,hc⟩ := hr.controlled he E hA.le
  obtain ⟨k,hk⟩ := Top.threshold C (fraction i * ε)
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨Y,Z,C,max k m,hT,hC,hc,fun n hn => hk n ((le_max_left _ _).trans hn),?_⟩
  intro n hn
  have hv : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right k m).trans hn
  linarith only [hm,hv]

theorem Orders.apply (o : Orders i ε κ E A Y₀ Z₀ C₀ n₀) (hr : Radius i κ H)
    (h : Energy b₀ (chart u w ρ) δ κ (fraction i * ε) H E A G)
    (n : ℕ) (hn : n₀ ≤ n) :
    Estimates b₀ (chart u w ρ) δ (fraction i * ε) H E G (Hierarchy.constant Y₀ Z₀) n := by
  have hl := o.high n hn
  have hp := o.low n hn
  obtain ⟨F,hF,hB⟩ := finite_slice h.top.toStrip n
  have hb := hB _ (left_mem_Icc.mpr b₀.time)
  exact ⟨fun _ hs => Hierarchy.compare h.top h.low o.comparison h.range n hs,
    ⟨F,hF,hb,Hierarchy.entrance_energy h.top h.low o.comparison h.range hp hb⟩,
    h.top.squares o.coefficient o.pos.le h.envelope hr.bound hl hp,
    Hierarchy.signed h.top h.low o.coefficient o.pos.le h.envelope hr.bound hl hp,
    fun _ hs => Hierarchy.reduced h.top h.low o.coefficient o.pos.le h.envelope hr.bound hl hp hs⟩

structure Incoming (q : ℕ) (ρ δ L κ M K H A G Y₀ Z₀ : ℝ) (n₀ : ℕ) (b₀ : Box)
    (u : Development (perturbedProblem ε ξ)) (w : Reference ε 1 R U τ a x i) : Prop
    extends Cell q ρ L κ M K b₀ u w where
  energy : Energy b₀ (chart u w ρ) δ κ (fraction i * ε) H (stateBound i ρ L κ M) A G
  ends : Hierarchy.EndSigns b₀ (chart u w ρ) (2*(Linearized.timingData i).curvature)
  curvature : b₀.On (fun z => (Linearized.timingData i).curvature/2 ≤
    Hierarchy.curvature (chart u w ρ) z)
  orders : ∀ n ≥ n₀, Estimates b₀ (chart u w ρ) δ (fraction i * ε) H (stateBound i ρ L κ M)
    G (Hierarchy.constant Y₀ Z₀) n

theorem uniform_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) :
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
            ∀ b, Fits ε (τ i) δ b →
              Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i) b u w := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,η,M,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,ha,hw,hd,hh⟩ :=
    from_data hN (q := q) (by omega)
  obtain ⟨S,T₀,hctrl⟩ := Regional.controlled
  choose V G hv hg hs using fun i => sizes i ρ L T₀
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,
    fun i => ⟨(ha i).cost,hv i,hg i⟩,hw,hd,?_⟩
  filter_upwards [hh,hctrl,eventually_all.mpr hs,
    eventually_all.mpr (fun i => thin i ρ L hd)] with ε he hc hsize hthin
  obtain ⟨T,U,τ,a,x,d,h,hs',hu⟩ := he
  choose Y Z C₀ n₀ ho using fun i =>
    orders (hκ i).toRadius h.time.pos (stateBound i ρ L (κ i) (M i)) (hv i)
  refine ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,fun ξ loc sz div => ?_⟩
  obtain ⟨u,hu',hf⟩ := hu ξ loc sz div
  refine ⟨u,hu',fun i => ?_⟩
  obtain ⟨w,hgap,t,g,ht,hv',hk,_,hb⟩ := hf i
  have result (b : Box) (fit : Fits ε (τ i) δ b) :
      Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i) b u w := by
    have c := (hb b fit).toCell
    have e := (hsize i).energy h g hgap hq ⟨S,hc⟩ (hs' i).flat (hκ i) hd hw fit c
    obtain ⟨hen,hb'⟩ := ends h g hgap (hthin i) hd hw hv' fit
    exact ⟨c,e,hen,hb',(ho i).apply (hκ i).toRadius e⟩
  exact ⟨w,hgap,t,g,ht,hv',hk,result _ (box_fits h.time.pos _ hd),result⟩

end MHDFourCusp.Terminal.EntranceCell
end
