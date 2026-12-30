import MHDFourCusp.RegularDevelopment

/-!
# Agreement on the open subgraph and the induction constraint

We propagate the constraint on a smooth piece. The greatest solution
has the same germs there, so this argument does not require a C²
hypothesis on the rest of its domain.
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
variable {d : Development (perturbedProblem ε ξ)} {z : Point}

structure InDevelopment (d : Development (perturbedProblem ε ξ)) (R : ℝ → ℝ) (V : Field) : Prop where
  inside : openRoof R ⊆ d.dom
  agrees : EqOn d.sol V (openRoof R)
  germ : ∀ z ∈ openRoof R, 0 < clock z → d.sol =ᶠ[𝓝 z] V
  smooth : ∀ z ∈ openRoof R, 0 < clock z → ContDiffAt ℝ ∞ d.sol z
  magnetic : ∀ z ∈ openRoof R, MaterialPath.physicalDiv d z = 0

theorem in_development (hr : Roof ε T R) (hc : Ball c) (v : Prefix R 1 (datum ε ξ) V)
    (hs : ∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c)
    (hd : Greatest d) (hξ : ∀ z, Divergence.datumDiv ξ z = 0) :
    InDevelopment d R V := by
  let f := piece hr hc v hs
  obtain ⟨hi,ha⟩ := hd f
  have hm (z) (hz : z ∈ openRoof R) (ht : 0 < clock z) : d.sol =ᶠ[𝓝 z] V :=
    eventually_of_mem (f.nhds_of_pos hz ht) (fun _ hy => ha hy)
  have h₂ : MaterialPath.InteriorC2 f :=
    fun _ _ _ => v.smooth.contDiffAt.of_le (by decide)
  have hb := MaterialPath.constraint_from_perturbation f (Subset.refl _) h₂
    (by rw [unwrap]; exact hξ)
  refine ⟨hi,ha,hm,fun z hz ht => v.smooth.contDiffAt.congr_of_eventuallyEq (hm z hz ht),?_⟩
  intro z hz
  rcases (show 0 ≤ clock z from hz.1).eq_or_lt with he|ht
  · rw [MaterialPath.initial_at d he.symm,MaterialPath.initial_divergence_eq d,unwrap]
    exact hξ _
  rw [MaterialPath.physicalDiv_eq d (hi hz) ht]
  have hh := hb z hz
  rw [MaterialPath.physicalDiv_eq f hz ht] at hh
  have eq := (hm z hz ht).fderiv_eq (𝕜 := ℝ)
  rw [Divergence.divB_eq ((v.smooth.contDiffAt.congr_of_eventuallyEq
    (hm z hz ht)).differentiableAt (by simp))]
  rw [Divergence.divB_eq (show DifferentiableAt ℝ f.sol z from
    v.smooth.differentiable (by simp) z)] at hh
  simp only [Divergence.spatial,eq]
  exact hh

theorem InDevelopment.spatial (h : InDevelopment d R V) (hr : Roof ε T R)
    (hs : s ∈ Ioo (0:ℝ) 1) (α : Word k) (y : Space) :
    spaceJet α (d.sol-planeLift U) (push R (event s y)) =
      spaceJet α (V-planeLift U) (push R (event s y)) := by
  have he : push R (event s y) ∈ openRoof R := by
    change 0 ≤ clock _ ∧ clock _ < R (axis _)
    simp only [clock_push,axis_push,clock_event,axis_event]
    exact ⟨mul_nonneg hs.1.le (hr.positive _),
      mul_lt_of_lt_one_left (hr.strictly _) hs.2⟩
  have ht : 0 < clock (push R (event s y)) := by
    rw [clock_push,clock_event]
    exact mul_pos hs.1 (hr.strictly _)
  have eq := (h.germ _ he ht).sub (Filter.EventuallyEq.refl _ (planeLift U))
  exact (PressureWord.jet_congr eq ((List.ofFn α).map some)).eq_of_nhds

end MHDFourCusp.MHD.CartesianEnergy
end
