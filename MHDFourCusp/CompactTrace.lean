import MHDFourCusp.GraphBootstrap

/-!
# Uniform continuity in graph time from tails

For a solution agreeing with the rest state outside a fixed
longitudinal interval, uniform continuity of all the required
jets follows on one compact transverse cell. The interval may
depend on the particular solution.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε L : ℝ} {n N : ℕ}
  {U : PlaneRays.Profile} {V W : Field}

def Tails (R : ℝ → ℝ) (θ : ℝ) (W : Field) :=
  ∃ L : ℝ, under R θ (fun z => L < |axis z| → W =ᶠ[𝓝 z] fun _ => 0)

theorem modulus_of_jets (N : ℕ) (hr : Region R)
    (hw : under R θ (fun z => ContDiffAt ℝ ∞ W z))
    (ht : ∃ L : ℝ, under R θ (fun z => L < |axis z| → ∀ k, ∀ α : Word k,
      spaceJet α W z = 0)) :
    TimeModulus N R θ W := by
  obtain ⟨L,hL⟩ := ht
  let D := Icc (0:ℝ) θ ×ˢ cell L
  let a : ℝ × Space → Point := fun p => push R (event p.1 p.2)
  let f : ℝ × Space → Orders N → State := fun p i => raw N W i (a p)
  have ha : Continuous a := (push_smooth hr.smooth).continuous.comp Box.event_cont
  have hc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have h : ContinuousOn f D := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun i => (spaceJet_smooth i.2
      (hw _ hp.1 _ (cell_subset L hp.2))).continuousAt.comp (f := a) ha.continuousAt
  intro d hd
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous h) d hd
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro s hs t ht hst z hz k hk α
  by_cases hy : |z 0| ≤ L
  · have hy' := mem_cell.mpr ⟨hy,hz⟩
    have hdist : dist (t,z) (s,z) < δ := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg _)]
      exact hst.trans_lt (half_lt_self hδ)
    have hi := hu (t,z) ⟨ht,hy'⟩ (s,z) ⟨hs,hy'⟩ hdist
    let i : Orders N := ⟨⟨k,by omega⟩,α⟩
    have h' := (dist_le_pi_dist (f (t,z)) (f (s,z)) i).trans hi.le
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans
      (by rwa [← dist_eq_norm] : ‖f (t,z) i - f (s,z) i‖ ≤ d)))
  · have hx := hL _ ht _ hz (by simpa only [axis_push,axis_event] using lt_of_not_ge hy)
    rw [hx _ α,norm_zero]
    exact add_nonneg (norm_nonneg _) hd.le

theorem modulus_of_tails (N : ℕ) (hr : Region R)
    (hw : under R θ (fun z => ContDiffAt ℝ ∞ W z)) (ht : Tails R θ W) :
    TimeModulus N R θ W := by
  obtain ⟨L,hL⟩ := ht
  apply modulus_of_jets N hr hw
  refine ⟨L,?_⟩
  intro t ht z hz ha k α
  have hx := hL _ ht _ hz ha
  rw [spaceJet,(PressureWord.jet_congr hx _).self_of_nhds,PressureWord.jet_zero]

theorem attained_of_tails (N : ℕ) (hr : Region R) (ht : θ ∈ Icc 0 1)
    (hu : under R θ (fun z => ContDiffAt ℝ ∞ V z))
    (hw : under R θ (fun z => ContDiffAt ℝ ∞ W z))
    (hs : under R θ (fun z => ∀ᶠ y in 𝓝 z, SolvesAt V y))
    (hp : periodic V) (hc : Tails R θ (V-W)) :
    Attained N R θ V W :=
  ⟨ht,hu,hs,hp,modulus_of_tails N hr
    (fun s h y hy => (hu s h y hy).sub (hw s h y hy)) hc⟩

end MHDFourCusp.MHD.CartesianEnergy
end
