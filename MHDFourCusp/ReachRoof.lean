import MHDFourCusp.RestartSeed

/-!
# Existence up to a regular roof

The first existence time can depend on the datum. The later steps
all use one radius obtained from the comparison estimate.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

variable {K : Set State}

theorem start_roof (hr : Roof ε T R) (hk : IsCompact K) (safe : GraphStep.Safe K)
    (hg : ContDiff ℝ ∞ g) (per : GraphStep.Periods g)
    (flat : ∃ D, ∀ z : Space, D ≤ |z 0| → g z = rest)
    (states : ∀ z, g z ∈ K) (h6 : GraphStep.Six (g - fun _ => rest) L) :
    ∃ θ > (0:ℝ), Reaches R g θ := by
  obtain ⟨D,hD⟩ := hr.flat_deriv
  obtain ⟨B,_,hb⟩ := GraphStep.HeightSix.bound hr.smooth_all hD
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have b₀ := GraphStep.from_six (contDiff_const.mul hr.smooth_all) hg
    (GraphStep.scaled_slope hr.smooth_all hr.slope hz) states h6 (hb 0 hz)
  simp only [zero_mul] at b₀
  obtain ⟨r,hp,J,_,_,start⟩ := GraphStep.uniform isOpen_univ hk safe (subset_univ K)
    (le_max_left (0:ℝ) (GraphStep.budget (L+B)))
  obtain ⟨V,v⟩ := start (fun _ => 0) g contDiff_const hg per
    (GraphStep.enlarge b₀ (le_max_right _ _))
  obtain ⟨_,u,_,hu,hm⟩ := hr.bounds
  let θ := min (r/2/u) 1
  have ht : 0 < θ := lt_min (by positivity) zero_lt_one
  have hθ : θ*u ≤ r/2 := (le_div_iff₀ hu).mp (min_le_left _ _)
  have he (z) (hz : Closed R θ z) : |clock z - 0| < r := by
    rw [sub_zero,abs_of_nonneg hz.1]
    exact hz.2.trans_lt ((mul_le_mul_of_nonneg_left (hm _).2 ht.le).trans_lt
      (hθ.trans_lt (half_lt_self hp)))
  obtain ⟨A,hA⟩ := v.tail contDiff_const ⟨0,fun x _ => by simp⟩ flat
  refine ⟨θ,ht,V,⟨ht.le,min_le_right _ _⟩,v.smooth,v.periods,v.trace,?_,A,fun z hz =>
    hA _ (he z hz)⟩
  intro z hz
  exact ((clock.continuous.sub continuous_const).abs.continuousAt.eventually_lt
    continuousAt_const (he z hz)).mono fun y hy => v.equation y hy

theorem reach_roof (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (hr : Roof ε T R) (he : ε ≤ 1) (safe : GraphStep.Safe (Metric.closedBall rest c))
    (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : Reference N ε B m L n T U τ x) (est : ComparisonFromData N q ε F p P T U)
    (loc : Localized ξ) (small : SmallData N P ε ξ) :
    ∃ V, Prefix R 1 (datum ε ξ) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
      (∀ s ∈ Icc (0:ℝ) 1, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
        energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
        ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
  obtain ⟨h₀,A,hA⟩ := initial_control hN h hr he ref loc small
  obtain ⟨θ,hθ,seed⟩ := start_roof hr (isCompact_closedBall rest c) safe
    (loc.datum_smooth ε) (loc.datum_periods ε) (loc.datum_tail ε)
    (fun z => by rw [Metric.mem_closedBall,dist_eq_norm]; exact (h₀ z).trans hc') hA
  obtain ⟨b,hb,H⟩ := restart_bound hN h hr he (fun _ hx => (safe _ hx).1) hc ref est small
  obtain ⟨V,v⟩ := H.finish hr (isCompact_closedBall rest c) safe hb.le hθ seed
  exact ⟨V,v,H.values v,est hr.toInterior hr.smooth_all (v.attained hr h N)
    (show Perturbed ε V ξ from v.initial) small⟩

end MHDFourCusp.MHD.CartesianEnergy
end
