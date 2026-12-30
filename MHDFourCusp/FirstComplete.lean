import MHDFourCusp.FirstArrival

/-!
# A lower bound on complete slabs for every greatest development

This result is used on the very same development as the tilted
histories. The horizontal reference is only a comparison field. The
solution in the conclusion is the prescribed greatest development.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open FullBoundary (Development Greatest)
open scoped ContDiff

variable {N q n P p : ℕ} {ε F r B m L : ℝ} {U : PlaneRays.Profile}
    {T : ℝ → ℝ} {τ x : Family → ℝ} {ξ : Space → State}

theorem Arrival.agree_open {v : Development (perturbedProblem ε ξ)}
    (a : Arrival N q F p T U v)
    {u : Development (perturbedProblem ε ξ)} (hu : Greatest u)
    (z : Point) (hz : z ∈ openRoof (lowered T (ε^50/2))) (ht : 0 < clock z) :
    z ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol z ∧
      (∀ᶠ y in 𝓝 z, Divergence.SolvesAt u.sol y) ∧ Divergence.divB u.sol z = 0 ∧
      ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (u.sol-planeLift U) z‖ ≤ ε^q/2 := by
  obtain ⟨dom,eq⟩ := a.unique u hu
  have hv := a.inside hz
  have inside : z ∈ u.dom := dom ▸ hv
  have hg : u.sol =ᶠ[𝓝 z] v.sol :=
    Filter.mem_of_superset (v.nhds_of_pos hv ht) fun _ hy => (eq hy).symm
  refine ⟨inside,(a.regular z hz ht).congr_of_eventuallyEq hg,
    MaterialPath.solves_near u (Subset.refl Ω) inside ht,?_,?_⟩
  · have reg := a.regular z hz ht
    have eqv := a.divB hz ht
    rw [Divergence.divB_eq (reg.differentiableAt (by simp))] at eqv
    rw [Divergence.divB_eq ((reg.congr_of_eventuallyEq hg).differentiableAt (by simp))]
    simp only [Divergence.spatial,hg.fderiv_eq]
    exact eqv
  · intro k hk α
    have heq := PressureWord.jet_congr (hg.sub (Filter.EventuallyEq.refl _ (planeLift U)))
      ((List.ofFn α).map some)
    rw [show spaceJet α (u.sol-planeLift U) z = spaceJet α (v.sol-planeLift U) z from heq.eq_of_nhds]
    exact a.small z hz ht k hk α

namespace ReferenceComparison

theorem first_complete (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∃ V, Regular (fun _ => τ Family.rightFast) V ε ∧
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∀ u : Development (perturbedProblem ε ξ), Greatest u →
      ∀ z : Point, 0 ≤ clock z → clock z < τ Family.rightFast-ε^50/2 →
        z ∈ u.dom ∧ (0 < clock z →
        ContDiffAt ℝ ∞ u.sol z ∧ (∀ᶠ y in 𝓝 z, Divergence.SolvesAt u.sol y) ∧
        Divergence.divB u.sol z = 0 ∧
        ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (u.sol-planeLift V) z‖ ≤ ε^q/2) := by
  obtain ⟨F,p,P,_,pos,arr⟩ := complete_reference hN hq hr
  refine ⟨P,pos,?_⟩
  filter_upwards [arr] with ε get D C T U τ a x g
  obtain ⟨V,v⟩ := Horizontal.reference_exists g
  refine ⟨V,v,?_⟩
  intro ξ smooth small div u greatest z ht h
  obtain ⟨d,reach⟩ := get g v ξ smooth small div
  have mem : z ∈ openRoof (lowered (fun _ => τ Family.rightFast) (ε^50/2)) := ⟨ht,h⟩
  exact ⟨(reach.unique u greatest).1 ▸ reach.inside mem,
    fun hp => (reach.agree_open greatest z mem hp).2⟩

end ReferenceComparison
end MHDFourCusp.MHD.CartesianEnergy
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Arrival.agree_open
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.first_complete
