import MHDFourCusp.RestartEnergy

/-!
# One budget at every attained time

The same compact state set and the same sixth order bound apply
at any fractional time of any solution with the prescribed data.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

def datum (ε : ℝ) (ξ : Space → State) (z : Space) := data ε (z 0) + ξ z

theorem Roof.parameter (h : Roof ε T R) {z : Point} (hz : Closed R θ z) :
    ∃ s ∈ Icc 0 θ, push R (event s (Cartesian.spaceProj 2 z)) = z := by
  have hr := h.strictly (axis z)
  refine ⟨clock z/R (axis z),⟨div_nonneg hz.1 hr.le,(div_le_iff₀ hr).mpr hz.2⟩,?_⟩
  rw [push_event]
  change event (clock z / R (axis z) * R (axis z)) _ = _
  rw [div_mul_cancel₀ _ hr.ne',GraphStep.event_of_point]

theorem Prefix.restrict (u : Prefix R θ g V) (h : Region R) (hs : s ∈ Icc 0 θ) :
    Prefix R s g V := by
  have he (z) (hz : Closed R s z) : Closed R θ z :=
    ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_right hs.2 (h.positive _))⟩
  obtain ⟨A,hA⟩ := u.tail
  exact ⟨⟨hs.1,hs.2.trans u.time.2⟩,u.smooth,u.periodic,u.initial,
    fun z hz => u.solves z (he z hz),A,fun z hz => hA z (he z hz)⟩

theorem periodic.slice (h : periodic V) (R : ℝ → ℝ) (s : ℝ) :
    GraphStep.Periods (restrictGraph R s V) := by
  intro i z
  have he : (z + (2*Real.pi) • (Pi.single i.succ 1 : Space)) 0 = z 0 := by
    simp [Pi.single_apply]
  rw [restrictGraph,restrictGraph,push_event,push_event,he,event,event,map_add,map_smul,
    Cartesian.spatial_single,← add_assoc]
  exact h i _

structure RestartBound (K : Set State) (b : ℝ) (R : ℝ → ℝ) (g : Space → State) : Prop where
  values : ∀ {θ V}, Prefix R θ g V → ∀ z, Closed R θ z → V z ∈ K
  slice : ∀ {θ V}, Prefix R θ g V →
    GraphStep.Bound K b (fun y => θ*R y) (restrictGraph R θ V)

theorem restart_bound (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (hr : Roof ε T R) (he : ε ≤ 1) (hK : Metric.closedBall rest c ⊆ Ω)
    (hc : ε^q/2+L*ε ≤ c) (ref : Reference N ε B m L n T U τ x)
    (est : ComparisonFromData N q ε F p P T U) (small : SmallData N P ε ξ) :
    ∃ b > (0:ℝ), RestartBound (Metric.closedBall rest c) b R (datum ε ξ) := by
  have hp := h.formation.endpoints.separation.positive
  have cmp {s V} (v : Prefix R s (datum ε ξ) V) :=
    est hr.toInterior hr.smooth_all (v.attained hr h N)
      (show Perturbed ε V ξ from v.initial) small
  have state {s V} (v : Prefix R s (datum ε ξ) V) (z) (hz : Closed R s z) :
      V z ∈ Metric.closedBall rest c := by
    obtain ⟨u,hu,heq⟩ := hr.parameter hz
    have ht := (cmp v).2 u hu 0 (by omega) (fun _ => 0) (Cartesian.spaceProj 2 z)
    rw [spaceJet_zero,heq,Pi.sub_apply] at ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub (V z) (planeLift U z) rest).trans
      ((add_le_add ht (ref.state _ (hr.below hp v.time hz))).trans hc)
  obtain ⟨A,hA⟩ := hr.flat_deriv
  obtain ⟨f,hi,hf⟩ := ref_majorant h he ref hr
  obtain ⟨b,hb,hs⟩ := GraphStep.uniform_six (isCompact_closedBall rest c) hK
    (ε^q/2+L*(ε^(102*(N+1)))⁻¹)
    (2*(F*(ε^p)⁻¹*datumEnergy N ξ+∫ z in cylinder, f z)) hr.smooth_all hr.slope hA
  refine ⟨b,hb,state,?_⟩
  intro s V v
  have ht := right_mem_Icc.mpr v.time.1
  have hw := (cmp v).1 s ht
  refine hs v.time (fun _ => v.smooth.contDiffAt)
    (fun z _ => v.solves _ (hr.toRegion.closed ht z))
    (fun z => state v _ (hr.toRegion.closed ht z)) ?_
    (restart_energy hN h hr v.smooth v.time hi (hf s v.time) hw.1 hw.2)
  intro z hz k _ hk α
  have hd := (cmp v).2 s ht k (by omega) α z
  have hj := ref_jets hp he ref h.formation.regular hr.toInterior v.time s ht z hz
    k (by omega) α
  have hf' := ref_smooth hp h.formation.regular hr.toInterior v.time s ht z hz
  have hed : spaceJet α V (push R (event s z)) =
      spaceJet α (V-planeLift U) (push R (event s z)) +
      spaceJet α (planeLift U) (push R (event s z)) := by
    rw [spaceJet,spaceJet,spaceJet,JetEstimate.jet_sub v.smooth.contDiffAt hf',sub_add_cancel]
  rw [hed]
  exact (norm_add_le _ _).trans (add_le_add hd hj)

end MHDFourCusp.MHD.CartesianEnergy
end
