import MHDFourCusp.RegularTheorem
import MHDFourCusp.UniformLocal

/-!
# Choosing regular and pressure estimates on the same solution

The horizontal stretches of the common upper graph are carried
through the construction. This is needed at the *actual* physical
positions of an entire interval of pressure labels.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

theorem stable_regular_uniform (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → StableRegular N q ε F p P T U := by
  obtain ⟨B,m,L,n,_,_,_,hg⟩ := regular_reference N hr
  obtain ⟨F,p,P,hF,hh⟩ := regular_stability hN hq hr
  obtain ⟨c,ball⟩ := exists_ball
  refine ⟨F,p,P+1,hF,Nat.succ_pos _,?_⟩
  filter_upwards [hh,hg,nearby_uniform ball.pos (L+8)] with ε he h₁ hc D C T U τ a x h ξ loc small hξ
  have est : ComparisonFromData N q ε F p P T U := Stability.data (he h) h.formation.regular
  have hq' := pow_le_pow_of_le_one hc.1.le hc.2.1 hq
  have hP : ε^(P+1) ≤ ε := pow_le_of_le_one hc.1.le hc.2.1 (Nat.succ_ne_zero P)
  exact arrival hN h hc.2.1 ball (by linarith only [hc.1,hc.2.2,hq',sq_nonneg ε])
    (by linarith only [hc.2.2,hP,sq_nonneg ε]) (h₁ h) (ComparisonFromData.raise est hc.1 hc.2.1) loc small hξ

end MHDFourCusp.MHD.CartesianEnergy

namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (StableRegular stable_regular_uniform)
open scoped ContDiff

variable {ε D r R ρ L F ζ : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}

structure Prepared (N q : ℕ) (ε D r R ρ L ζ F : ℝ) (p P : ℕ) (C : Family → ℝ)
    (T : ℝ → ℝ) (U : PlaneRays.Profile) (τ a x : Family → ℝ)
    (d : Development (planeProblem ε)) : Prop where
  ready : Ready ε 1 D r C T U τ a x
  plane : PlaneConclusion ε 1 D r C T U τ a x d
  flat : Horizontal ε 1 T U τ
  stability : StableRegular N q ε F p P T U
  charts : ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
    ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
      Reference.UniformLocal d w (fixedSelection i) t (R/4) ζ

theorem prepare (hN : 6 ≤ N) (hq : 2 ≤ q) :
    ∃ (D r R ρ L ζ F : ℝ) (p P : ℕ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < L ∧ 0 < ζ ∧ 0 < F ∧
      0 < P ∧ (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        Prepared N q ε D r R ρ L ζ F p P C T U τ a x d := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := plane_formation_plateaus zero_lt_one
  obtain ⟨K,B,hb⟩ := controlled
  obtain ⟨F,p,P,hF,hP,hreg⟩ := stable_regular_uniform hN hq hr
  obtain ⟨R,hR,hw⟩ := uniform_pressure 1 C
  obtain ⟨ρ,L,hρ,hL,hg⟩ := uniform_gap 1 C hR.1
  obtain ⟨ζ,hζ,hl⟩ := uniform_local fixedSelection C L zero_lt_one hR.1
  refine ⟨D,r,R,ρ,L,ζ,F,p,P,C,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,?_⟩
  filter_upwards [h,nondegenerate hD.le zero_lt_one hr hr' C,start,hb,
    hreg,hw,hg,hl,self_mem_nhdsWithin] with ε he h₁ h₀ hctrl reg hu gap localG hε
  obtain ⟨T,U,τ,a,x,hf,ht,flat⟩ := he
  have hd : Ready ε 1 D r C T U τ a x :=
    ⟨hf,hr',ht,h₁ T U τ a x hf,h₀,K,B,hctrl⟩
  obtain ⟨d,sol⟩ := hd.conclusion
  refine ⟨T,U,τ,a,x,d,hd,sol,flat,reg hd,fun i => ?_⟩
  obtain ⟨ch⟩ := incoming_chart hd i
  obtain ⟨_,hK⟩ := hd.band i
  obtain ⟨A⟩ := hK.pressure_jets (hd.edges i)
  obtain ⟨hpt,_⟩ := contact_estimate hd i ch
  obtain ⟨hs,hm⟩ := hu hd i ch
  let w : Reference ε 1 R U τ a x i :=
    ⟨ch,A,on_band hd i ch,hpt,hR,denom_ne _ hε,hs,hm⟩
  have ha := gap hd i w
  have hv := localG hd sol i w ha.toAccurate
  rw [min_eq_right (show R/4 ≤ 1/2 by linarith only [hR.2])] at hv
  exact ⟨w,ha,hv⟩

end MHDFourCusp.Terminal
end
