import MHDFourCusp.RegularInterior

/-!
# One perturbed development for every regular entrance graph

Choose the derivative count and the desired gain before choosing the
Sobolev radius. All graphs are compared in one greatest development.
At time zero use the initial trace, as a greatest development need
not specify its extension to negative times.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

open Cusp.FullBoundary
variable {d : Development (perturbedProblem ε ξ)}

def IntegralBound (N : ℕ) (F : ℝ) (p : ℕ) (R : ℝ → ℝ)
    (d : Development (perturbedProblem ε ξ)) (U : PlaneRays.Profile) :=
  ∀ s ∈ Ioo (0:ℝ) 1, IntegrableOn (squares R s (raw N (d.sol-planeLift U))) cylinder ∧
    energy R s (raw N (d.sol-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ

structure Arrival (N q : ℕ) (F : ℝ) (p : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (d : Development (perturbedProblem ε ξ)) : Prop where
  greatest : Greatest d
  union : d.dom = unionDom (perturbedProblem ε ξ)
  graphs : ∀ R, Roof ε T R → IntegralBound N F p R d U
  inside : openRoof (lowered T (ε^50/2)) ⊆ d.dom
  magnetic : ∀ z ∈ openRoof (lowered T (ε^50/2)), MaterialPath.physicalDiv d z = 0
  oblique : ∀ z ∈ openRoof (lowered T (ε^50/2)), d.sol z ∈ MHD.oblique
  regular : ∀ z ∈ openRoof (lowered T (ε^50/2)), 0 < clock z → ContDiffAt ℝ ∞ d.sol z
  small : ∀ z ∈ openRoof (lowered T (ε^50/2)), 0 < clock z →
    ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (d.sol-planeLift U) z‖ ≤ ε^q/2

theorem Arrival.unique (a : Arrival N q F p T U d)
    (d' : Development (perturbedProblem ε ξ)) (h : Greatest d') :
    d.dom = d'.dom ∧ EqOn d.sol d'.sol d.dom := greatest_unique a.greatest h

theorem Arrival.divB (a : Arrival N q F p T U d)
    {z} (hz : z ∈ openRoof (lowered T (ε^50/2))) (ht : 0 < clock z) :
    Divergence.divB d.sol z = 0 :=
  (MaterialPath.physicalDiv_eq d (a.inside hz) ht).symm.trans (a.magnetic z hz)

theorem shifted_inside (h : Ready ε 1 D r C T U τ a x)
    (g : Reference N ε B m L n T U τ x) {z} (hz : z ∈ openRoof (lowered T (ε^50/2))) :
    ∃ R, Roof ε T R ∧ z ∈ openRoof R := by
  have hp := h.formation.endpoints.separation.positive
  have hj : ε^50/2 < T (axis z)-clock z := by
    have he : clock z < T (axis z)-ε^50/2 := hz.2
    linarith
  have ho := lt_min (half_lt_self (pow_pos hp 50)) hj
  obtain ⟨u,hu,hm⟩ := exists_between ho
  exact ⟨_,Roof.shifted hp h g.toOnGraph hu (hm.le.trans (min_le_left _ _)),
    hz.1,show clock z < T (axis z)-u from by linarith only [hm.trans_le (min_le_right _ _)]⟩

theorem arrival (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : Reference N ε B m L n T U τ x) (est : ComparisonFromData N q ε F p P T U)
    (loc : Localized ξ) (small : SmallData N P ε ξ) (hξ : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∃ d : Development (perturbedProblem ε ξ), Arrival N q F p T U d := by
  have hp := h.formation.endpoints.separation.positive
  have reach := fun {R} (hr : Roof ε T R) =>
    reach_roof hN h hr he ball.safe hc hc' ref est loc small
  have hr := Roof.shifted hp h ref.toOnGraph (half_lt_self (pow_pos hp 50)) le_rfl
  obtain ⟨V,v,vs,-⟩ := reach hr
  obtain ⟨d,hd,hu,-⟩ := Cauchy.maximal domain_open (Subset.refl Ω) (piece hr ball v vs)
  have point (z) (hz : z ∈ openRoof (lowered T (ε^50/2))) :
      z ∈ d.dom ∧ MaterialPath.physicalDiv d z = 0 ∧ d.sol z ∈ MHD.oblique ∧
      (0 < clock z → ContDiffAt ℝ ∞ d.sol z ∧
        ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (d.sol-planeLift U) z‖ ≤ ε^q/2) := by
    obtain ⟨R,hR,hy⟩ := shifted_inside h ref hz
    obtain ⟨W,w,ws,_,bound⟩ := reach hR
    have a := in_development hR ball w ws hd hξ
    refine ⟨a.inside hy,a.magnetic _ hy,(a.agrees hy).symm ▸
      ball.oblique (ws z (openRoof.closed hy)),?_⟩
    intro ht
    refine ⟨a.smooth _ hy ht,?_⟩
    intro k hk α
    have eq := (a.germ _ hy ht).sub (Filter.EventuallyEq.refl _ (planeLift U))
    have heq : spaceJet α (d.sol-planeLift U) z = spaceJet α (W-planeLift U) z :=
      (PressureWord.jet_congr eq ((List.ofFn α).map some)).eq_of_nhds
    rw [heq]
    obtain ⟨s,hs,he⟩ := hR.parameter (openRoof.closed hy)
    have hb := bound s hs k hk α (Cartesian.spaceProj 2 z)
    rwa [he] at hb
  refine ⟨d,hd,hu,?_,fun z hz => (point z hz).1,fun z hz => (point z hz).2.1,
    fun z hz => (point z hz).2.2.1,fun z hz ht => ((point z hz).2.2.2 ht).1,
    fun z hz ht => ((point z hz).2.2.2 ht).2⟩
  intro R hR s hs
  obtain ⟨W,w,ws,hi,-⟩ := reach hR
  have a := in_development hR ball w ws hd hξ
  have eq : squares R s (raw N (d.sol-planeLift U)) = squares R s (raw N (W-planeLift U)) := by
    funext z
    unfold squares squareSum
    exact Finset.sum_congr rfl (fun i _ => by rw [raw,raw,a.spatial hR hs])
  rw [energy,eq]
  exact hi s (Ioo_subset_Icc_self hs)

end MHDFourCusp.MHD.CartesianEnergy
end
