import MHDFourCusp.CompactTrace

/-!
# Regular comparison from the four-family datum

Fix a derivative count and a desired power of smallness. Only
then choose the initial exponent. Each estimate refers to the
same plane solution on the same greatest development. This is
an a priori theorem for the perturbation on its attained region.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F : ℝ} {n N p P q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field}

def SmallData (N P : ℕ) (ε : ℝ) (ξ : Space → State) : Prop :=
  IntegrableOn (datumDensity N ξ) cylinder ∧ datumEnergy N ξ ≤ ε^(2*P)

def Perturbed (ε : ℝ) (V : Field) (ξ : Space → State) :=
  ∀ z, V (event 0 z) = data ε (z 0) + ξ z

theorem Perturbed.initial_eq {ξ : Space → State} (hv : Perturbed ε V ξ)
    (hu : Regular T U ε) : initial (V-planeLift U) = ξ := by
  funext z
  have he : planeProj (event 0 z) = (0,z 0) := by
    change (clock _,axis _) = _
    rw [clock_event,axis_event]
  rw [initial,Pi.sub_apply,hv,planeLift,Function.comp_apply,he,hu.datum.initial,
    add_sub_cancel_left]

def ComparisonFromData (N q : ℕ) (ε F : ℝ) (p P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ {R θ V ξ}, Interior ε T R → ContDiff ℝ ∞ R → Attained N R θ V (planeLift U) →
    Perturbed ε V ξ → SmallData N P ε ξ →
    (∀ s ∈ Icc 0 θ, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
      energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ) ∧
    ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
      ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2

theorem Stability.data (h : Stability N q ε F p P T U) (hu : Regular T U ε) :
    ComparisonFromData N q ε F p P T U := by
  intro R θ V ξ hi hr b hv small
  have he := hv.initial_eq hu
  rw [← he] at small
  have hw := h hi hr b small.1 small.2
  exact ⟨fun s hs => ⟨hw.integral s hs,by rw [← he]; exact hw.bound s hs⟩,hw.small⟩

theorem estimates_from_data (hN : 6 ≤ N) (hq : 2 ≤ q) :
    ∃ (D r R ρ B m L F : ℝ) (C H I : Family → ℝ) (n p P : ℕ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < B ∧ 0 < m ∧ 0 < L ∧
      0 < F ∧ (∀ i, 0 < C i ∧ 0 < H i ∧ 0 < I i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        Reference N ε B m L n T U τ x ∧
        (∀ h, ε^50/2 < h → h ≤ ε^50 → Interior ε T (lowered T h)) ∧
        ComparisonFromData N q ε F p P T U ∧
        ∀ i, ∃ w : Terminal.Reference ε 1 R U τ a x i,
          Terminal.Dynamics ε D r R ρ (H i) (I i) C T U τ a x d i w := by
  obtain ⟨D,r,R,ρ,B,m,L,C,H,I,n,hD,hr,hR,hρ,hB,hm,hL,hi,h⟩ := RegularCost.from_data N
  obtain ⟨F,p,P,hF,hp⟩ := regular_stability hN hq hr
  refine ⟨D,r,R,ρ,B,m,L,F,C,H,I,n,p,P,hD,hr,hR,hρ,hB,hm,hL,hF,hi,?_⟩
  filter_upwards [h,hp,self_mem_nhdsWithin] with ε he h₁ hε
  obtain ⟨T,U,τ,a,x,d,sol,g,hg⟩ := he
  obtain ⟨w,hw⟩ := hg .rightFast
  exact ⟨T,U,τ,a,x,d,sol,g,fun _ => down hε g.toOnGraph,
    Stability.data (h₁ hw.reference.ready) sol.formation.regular,hg⟩

end MHDFourCusp.MHD.CartesianEnergy
end
