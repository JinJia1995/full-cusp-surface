import MHDFourCusp.GeneralRestartEnergy

/-!
# One admissible restart cost for all prefixes on a fixed roof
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

structure StepBound (β : ℝ) (K : Set State) (b : ℝ) (R : ℝ → ℝ) (g : Space → State) : Prop where
  values : ∀ {θ V}, Stage β R θ g V → ∀ z, Closed R θ z → V z ∈ K
  slice : ∀ {θ V}, Stage β R θ g V →
    GraphStep.Centered.Bound (background β) K b (fun y => θ*R y) (restrictGraph R θ V)

theorem restart_bound (hN : 6 ≤ N) (hG : ∀ y, G y ≤ d.L/ε)
    (hr : Roof ε G R) (hK : Metric.closedBall (background β) c ⊆ Ω)
    (hc : ε^q/2+L*ε ≤ c) (ref : General.Reference N n β φ ε B L d τ G T U)
    (est : FromData N q ε F p P β φ G U) (small : SmallData N P ε ξ) :
    ∃ b > (0:ℝ), StepBound β (Metric.closedBall (background β) c) b R (General.datum β φ ε ξ) := by
  have cmp {s V} (v : Stage β R s (General.datum β φ ε ξ) V) :=
    est hr.toInterior hr.smooth_all (v.attained hr ref hG N)
      (show Starts β φ ε V ξ from v.initial) small
  have state {s V} (v : Stage β R s (General.datum β φ ε ξ) V) (z) (hz : Closed R s z) :
      V z ∈ Metric.closedBall (background β) c := by
    obtain ⟨u,hu,heq⟩ := hr.parameter hz
    have ht := (cmp v).2 u hu 0 (by omega) (fun _ => 0) (Cartesian.spaceProj 2 z)
    rw [spaceJet_zero,heq,Pi.sub_apply] at ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub (V z) (planeLift U z) (background β)).trans
      ((add_le_add ht (ref.state _ (closed_buf hr v.time hz)).small).trans hc)
  obtain ⟨A,hA⟩ := hr.flat_deriv
  obtain ⟨f,hi,hf⟩ := reference_majorant ref hG hr
  obtain ⟨b,hb,hs⟩ := GraphStep.Centered.uniform_six (background β) (isCompact_closedBall (background β) c) hK
    (ε^q/2+L*(ε^(102*(N+1)))⁻¹)
    (2*(F*(ε^p)⁻¹*datumEnergy N ξ+∫ z in cylinder, f z)) hr.smooth_all hr.slope hA
  refine ⟨b,hb,state,?_⟩
  intro s V v
  have ht := right_mem_Icc.mpr v.time.1
  have hw := (cmp v).1 s ht
  refine hs v.time (fun _ => v.smooth.contDiffAt)
    (fun z _ => v.solves _ (hr.toRegion.closed ht z))
    (fun z => state v _ (hr.toRegion.closed ht z)) ?_
    (stage_energy hN ref hr v.smooth v.time hi (hf s v.time) hw.1 hw.2)
  intro z hz k _ hk α
  have hd := (cmp v).2 s ht k (by omega) α z
  have hj := lift_jets ref hr.toInterior v.time s ht z hz
    k (by omega) α
  have hf' := lift_smooth ref hr.toInterior v.time s ht z hz
  have hed : spaceJet α V (push R (event s z)) =
      spaceJet α (V-planeLift U) (push R (event s z)) +
      spaceJet α (planeLift U) (push R (event s z)) := by
    rw [spaceJet,spaceJet,spaceJet,JetEstimate.jet_sub v.smooth.contDiffAt hf',sub_add_cancel]
  rw [hed]
  exact (norm_add_le _ _).trans (add_le_add hd hj)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.restart_bound
