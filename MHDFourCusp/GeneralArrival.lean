import MHDFourCusp.GeneralArrivalRegion

/-!
# A common greatest development for all regular portions of a perturbed graph
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
variable {ρ l : ℝ} {t x : Family → ℝ} {S : Set State}

/-- The representative on a closed prefix has actual spatial derivatives at
both ends. Physical derivatives of the greatest solution are asserted only
at positive times strictly below the graph. -/
structure Controlled (N q : ℕ) (ε F : ℝ) (p : ℕ) (β : ℝ) (φ : ℝ → State)
    (ξ : Space → State) (c : ℝ) (R : ℝ → ℝ) (U : PlaneRays.Profile) (V : Field) : Prop where
  stage : Stage β R 1 (General.datum β φ ε ξ) V
  safe : ∀ z, Closed R 1 z → V z ∈ Metric.closedBall (background β) c
  integrals : ∀ s ∈ Icc (0:ℝ) 1, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
    energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ
  estimates : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
    ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2

theorem Controlled.at_point (h : Controlled N q ε F p β φ ξ c R U V)
    (hr : Roof ε G R) {z} (hz : Closed R 1 z) (hk : k+3 ≤ N) (α : Word k) :
    ‖spaceJet α (V-planeLift U) z‖ ≤ ε^q/2 := by
  obtain ⟨s,hs,heq⟩ := hr.parameter hz
  exact heq ▸ h.estimates s hs k hk α (Cartesian.spaceProj 2 z)

structure Arrival (N q : ℕ) (ε F : ℝ) (p : ℕ) (β : ℝ) (φ : ℝ → State)
    (ξ : Space → State) (c : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile)
    {S : Set State} (v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) : Prop where
  greatest : Greatest v
  union : v.dom = unionDom (Cauchy.problem S (cauchyDatum β φ ε ξ))
  physical : Slab.Physical v
  graphs : ∀ R, Roof ε G R → ∃ V, Controlled N q ε F p β φ ξ c R U V ∧
    openRoof R ⊆ v.dom ∧ EqOn v.sol V (openRoof R)
  inside : openRoof (lowered G (ε^50/2)) ⊆ v.dom
  range : ∀ z ∈ openRoof (lowered G (ε^50/2)), v.sol z ∈ Metric.closedBall (background β) c
  smooth : ∀ z ∈ openRoof (lowered G (ε^50/2)), 0 < clock z → ContDiffAt ℝ ∞ v.sol z
  comparison : ∀ z ∈ openRoof (lowered G (ε^50/2)), 0 < clock z →
    ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (v.sol-planeLift U) z‖ ≤ ε^q/2

theorem arrival (hN : 6 ≤ N) (hβ : β ∈ fields) (hφ : PlaneProfile φ)
    (henv : Envelope τ x l r (d.L/ε) G) (hl : ε^50 < l)
    (safe : Slab.Safe ρ) (hcρ : c < ρ)
    (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : General.Reference N n β φ ε B L d τ G T U)
    (est : FromData N q ε F p P β φ G U)
    (loc : Localized ξ) (small : SmallData N P ε ξ) (hξ : ∀ z, Divergence.datumDiv ξ z = 0)
    (hS : IsOpen S) (hΩ : S ⊆ Ω) (incl : Metric.ball (background β) ρ ⊆ S) :
    ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
      Arrival N q ε F p β φ ξ c G U v := by
  have hr := roof henv hl (half_lt_self (pow_pos ref.amplitude.1 50)) le_rfl
  have ready (R) (hR : Roof ε G R) :
      ∃ V, Controlled N q ε F p β φ ξ c R U V := by
    obtain ⟨V,v,hv,hi,h⟩ := reach_roof hN hβ hφ (fun y => (henv.graph.bounds y).2) hR
      (safe_graph (safe.shrink hcρ.le) hβ) hc hc' ref est loc small
    exact ⟨V,v,hv,hi,h⟩
  let piece {R} (hR : Roof ε G R) {V} (h : Controlled N q ε F p β φ ξ c R U V) :=
    Slab.enlarge incl ((h.stage.regular (fun z hz =>
      Metric.closedBall_subset_ball hcρ (h.safe z hz))).development (safe.cone hβ).1 hR.admissible)
  obtain ⟨V,v⟩ := ready _ hr
  obtain ⟨u,hg,dom,_⟩ := Cauchy.maximal hS hΩ (piece hr v)
  have point (z) (hz : z ∈ openRoof (lowered G (ε^50/2))) :
      z ∈ u.dom ∧ u.sol z ∈ Metric.closedBall (background β) c ∧
        (0 < clock z → ContDiffAt ℝ ∞ u.sol z ∧
          ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (u.sol-planeLift U) z‖ ≤ ε^q/2) := by
    obtain ⟨R,hR,hy⟩ := covered henv ref.amplitude.1 hl hz
    obtain ⟨W,w⟩ := ready R hR
    obtain ⟨hi,eq⟩ := hg (piece hR w)
    have use : u.sol z = W z := eq hy
    refine ⟨hi hy,use.symm ▸ w.safe _ (openRoof.closed hy),?_⟩
    intro ht
    have germ : u.sol =ᶠ[𝓝 z] W :=
      eventually_of_mem ((piece hR w).nhds_of_pos hy ht) (fun _ he => eq he)
    refine ⟨w.stage.smooth.contDiffAt.congr_of_eventuallyEq germ,?_⟩
    intro k hk α
    have same := germ.sub (Filter.EventuallyEq.refl _ (planeLift U))
    have jets : spaceJet α (u.sol-planeLift U) z = spaceJet α (W-planeLift U) z :=
      (PressureWord.jet_congr same ((List.ofFn α).map some)).eq_of_nhds
    rw [jets]
    exact w.at_point hR (openRoof.closed hy) hk α
  have div := datum_div hφ β ε (loc.smooth.differentiable (by simp)) hξ
  refine ⟨u,hg,dom,MaterialPath.physical_C1 u hΩ div,?_,fun z hz => (point z hz).1,
    fun z hz => (point z hz).2.1,fun z hz ht => ((point z hz).2.2 ht).1,
    fun z hz ht => ((point z hz).2.2 ht).2⟩
  intro R hR
  obtain ⟨W,w⟩ := ready R hR
  exact ⟨W,w,hg (piece hR w)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Controlled.at_point
#print axioms MHDFourCusp.MHD.General.Comparison.arrival
