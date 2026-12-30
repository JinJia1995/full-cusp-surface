import MHDFourCusp.EntranceEstimateIntegral
import MHDFourCusp.SmallWeightClosing

/-!
# The local pressure test on an incoming Cauchy cell

Fix the order and a coefficient bound C before choosing the chart.
The test uses this bound only on the actual tube. The same lower
multiplier gives both the differential and spacetime estimates.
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
open MHD.PressureWord
open MHD.PressureWord.Hierarchy (augmented sliceSup damping vol)
open MHD.PressureWord.Top (μ)
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C₀ τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K A S C : ℝ} {B : Box} {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ : ℝ}

structure LocalPlan (i : Family) (ε ρ δ L κ M A G Y Z S : ℝ) (n : ℕ) (C : ℝ) where
  B₁ : ℝ
  C₁ : ℝ
  recovery : Recovery.Bounds (branch i ε) rest κ (stateBound i ρ L κ M)
    (allowance i) B₁ Y Z C₁ (rangeSet κ (stateBound i ρ L κ M))
  k : Closing.LocalConstants (branch i ε) rest κ (stateBound i ρ L κ M) A (fraction i * ε)
    (rangeSet κ (stateBound i ρ L κ M)) (allowance i) Y Z (capCurvature i) G S
    (collarFloor i δ) n C
  ν₀ : ℝ
  Δ : ℝ
  design : LowerMatrix.Plan k.G k.L₁ Z (fraction i)
    (LowerTest.level n (productBound i ρ L κ M G S) k.A k.L₂ Y Z) ν₀ Δ

theorem local_plans (hr : LowRadius i κ H) (hε : 0 < ε) (hd : 0 < δ)
    (ha : 0 < A₀)
    (cmp : StripNorm.UniformTest (symbols (branch i ε)) Top.form
      (rangeSet κ (stateBound i ρ L κ M)) Y₀ Z₀)
    (G₀ : ℝ) (hc : 0 ≤ C) (ho : Top.Large n C (fraction i * ε))
    (hp : 2 ≤ 9/10 * (n:ℝ) - 6/5 * Weights.s₀ 3) (hn : 16 ≤ n) (hS : 1 ≤ S) :
    Nonempty (LocalPlan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n C) := by
  obtain ⟨B₁,C₁,g⟩ := hr.toRadius.recovery hε cmp
  obtain ⟨reg,dom,_⟩ := hr.toRadius.region hε (stateBound i ρ L κ M)
  obtain ⟨k⟩ := Closing.localConstants g reg dom hc (hr.toRadius.envelope ε) hr.bound
    ha.le ho hp hn (capCurvature i) G₀ hS (collarFloor_pos i hd)
  obtain ⟨ν₀,Δ,design⟩ := LowerMatrix.plan k.G
    (LowerTest.level n (productBound i ρ L κ M G₀ S) k.A k.L₂ Y₀ Z₀)
    k.first.large g.test.metric (fraction_pos i)
  exact ⟨⟨B₁,C₁,g,k,ν₀,Δ,design⟩⟩

namespace LocalPlan
variable (p : LocalPlan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n C)

def floor := LowerMatrix.floor (lower i) p.Δ
def price (η T : ℝ) := p.k.high +
  LowerTest.fee n Y₀ p.k.L₁ p.k.L₂ (productBound i ρ L κ M G₀ S) p.k.P
    (fraction i*ε) η T * Hierarchy.constant Y₀ Z₀
def boundary (B : Box) (A : ℝ) := Hierarchy.collarPrice B n p.k.collar A
def height := p.ν₀/ε
def width := p.Δ*ε^2

theorem floor_pos : 0 < p.floor := LowerMatrix.floor_pos (lower_pos i) p.design.width

def Differential (B : Box) (f : PressureRows.Chart) (ψ : ℝ → ℝ) (A : ℝ) :=
  ∀ s ∈ Ico B.start B.stop, sliceSup B f n S s →
    ∃ v, HasDerivWithinAt (Hierarchy.energy B f ψ p.height n) v (Ici s) s ∧
    v + 1/2 * damping B f ψ p.height (fraction i*ε) (fraction i*ε) n s ≤
      p.price (p.floor*ε^4) p.height * μ B f s ^ (-(9:ℝ)/10) *
        augmented B f ψ p.height n s + p.boundary B A

def Integrated (B : Box) (f : PressureRows.Chart) (A : ℝ) :=
  ∃ ψ, LowerMatrix.Profile ψ p.width ∧
    Closing.SpaceTime B f ψ p.height (fraction i*ε) (fraction i*ε) n
      (p.price (p.floor*ε^4) p.height) (p.boundary B A)

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C₀ T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
  (m : Incoming q ρ δ L κ M K H A₀ G₀ Y₀ Z₀ n₀ B u w)
  (hc : Top.ControlledOn B (chart u w ρ) C)
include h g hg hd hf hδ hχ m hc

theorem estimates (ha : Edge B (chart u w ρ) δ n A) :
    ∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B (chart u w ρ) ψ A ∧
      (Interior B (chart u w ρ) n S →
        Closing.SpaceTime B (chart u w ρ) ψ p.height (fraction i*ε) (fraction i*ε) n
          (p.price (p.floor*ε^4) p.height) (p.boundary B A)) := by
  obtain ⟨ψ,hψ,hT,hb,hr⟩ := p.design.prepare m.energy.top m.energy.low
    p.k.first.large p.recovery.test.metric h.time.pos h.time.small le_rfl p.floor_pos
      (label_exterior h g hg hd hf p.design.width)
  have he := entrance_collar h g hg hd hf hδ hχ ha
  have hp := mul_pos (fraction_pos i) h.time.pos
  have hj := mul_pos p.floor_pos (pow_pos h.time.pos 4)
  have ht := (div_pos p.design.strength h.time.pos).le
  have hdif : p.Differential B (chart u w ρ) ψ A := fun s hs hh =>
    Closing.LocalConstants.differential (q := chart u w ρ) p.k p.recovery hT hc hb
      m.toCell.small m.ends hp hj ht hr hs hh (he.flux hb (Ico_subset_Icc_self hs))
  refine ⟨ψ,hψ,hdif,fun hi s hs => ?_⟩
  have cu : ContinuousOn (augmented B (chart u w ρ) ψ p.height n) (Icc B.start B.stop) :=
    (continuousOn_const (c := vol B B.start)).add (Hierarchy.energy_cont hT p.height n)
  refine Closing.accumulate hT.clock
    (Closing.LocalConstants.coefficient_nonneg (q := chart u w ρ) p.k p.recovery hp hj ht)
    (Closing.LocalConstants.edgeCost_nonneg (q := chart u w ρ) p.k B A) cu
    (continuousOn_const.mul (Hierarchy.damping_cont hT p.height (fraction i*ε) n)) ?_ ?_ hs
  · intro r hx
    obtain ⟨hE,hW⟩ := Hierarchy.nonneg hT hb n hx
    exact ⟨add_nonneg (Hierarchy.vol_pos B hx) hE,mul_nonneg (by norm_num) hW⟩
  · intro r hx
    have hx' := Ico_subset_Icc_self hx
    obtain ⟨v,hv,hv'⟩ := hdif r hx
      (hi.products p.k.order p.k.products hx' (hT.clock.pos r hx') (hT.mu_le_one hx'))
    exact ⟨v,hv.const_add (vol B B.start),hv'⟩

theorem apply (ha : Edge B (chart u w ρ) δ n A) :
    ∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B (chart u w ρ) ψ A := by
  obtain ⟨ψ,hψ,hdif,_⟩ := p.estimates h g hg hd hf hδ hχ m hc ha
  exact ⟨ψ,hψ,hdif⟩

theorem integrated (ha : Edge B (chart u w ρ) δ n A)
    (hi : Interior B (chart u w ρ) n S) : p.Integrated B (chart u w ρ) A := by
  obtain ⟨ψ,hψ,_,hsp⟩ := p.estimates h g hg hd hf hδ hχ m hc ha
  exact ⟨ψ,hψ,hsp hi⟩

end LocalPlan
end MHDFourCusp.Terminal.EntranceCell
end
