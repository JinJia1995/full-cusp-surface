import MHDFourCusp.ReferenceLift

/-!
# The zeroth order regular perturbation estimate

Only the bootstrap on the value and the first spatial derivatives
is imposed. The amplitude threshold is independent of the chosen
intermediate graph and of the fraction of the graph attained.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L c : ℝ} {n N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {z : Point} {V : Field}

structure Bootstrap (ε : ℝ) (R : ℝ → ℝ) (θ : ℝ) (V W : Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  smooth : under R θ (fun z => ContDiffAt ℝ 1 V z)
  equation : under R θ (SolvesAt V)
  periods : periodic V
  small : under R θ (fun z => ‖(V-W) z‖ ≤ ε^2)
  first : under R θ (fun z => SpatialBound (V-W) z (ε^2))

theorem enlarge (he : 0 < ε) (he' : ε ≤ 1) (B : ℝ) (τ : Family → ℝ) (s : ℝ) :
    ε^2 + majorant ε B τ s ≤ majorant ε (B+1) τ s := by
  have h : ε^2 ≤ ε := pow_le_of_le_one he.le he' (by decide)
  have h' := majorant_base he (zero_le_one : (0:ℝ) ≤ 1) τ s
  unfold majorant at *
  linarith only [h,h']

theorem constant_scale (ε B c : ℝ) (τ : Family → ℝ) :
    (fun t => c * majorant ε B τ t) = majorant ε (c*B) τ := by
  ext t
  rw [majorant,majorant,mul_assoc]

theorem upper_time (he : 0 < ε) (g : Ready ε 1 D r C T U τ a x)
    (hr : Interior ε T R) (y : ℝ) : R y ≤ horizon/ε := by
  have h := hr.margin y
  exact ((h.trans (sub_lt_self _ (half_pos (pow_pos he 50)))).trans
    (g.tops.horizon_bound y)).le

structure Nearby (K : Set State) (R G : ℝ → ℝ) (θ : ℝ) (V W : Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  perturbed : Solution K R θ V
  background : Solution K R θ W
  left : under R θ (fun z => SpatialBound V z (G (clock z)))
  right : under R θ (fun z => SpatialBound W z (G (clock z)))

theorem nearby (he : 0 < ε) (he' : ε ≤ 1) (hl : ε^2+L*ε ≤ c)
    (g : Reference N ε B m L n T U τ x) (h : Regular T U ε)
    (hr : Interior ε T R) (b : Bootstrap ε R θ V (planeLift U)) :
    Nearby (Metric.closedBall rest c) R (majorant ε (B+1) τ) θ V (planeLift U) := by
  have v := ref_solution he g h hr b.time (by linarith only [hl,sq_nonneg ε] : L*ε ≤ c)
  have grad := ref_gradient he g h hr b.time
  refine ⟨b.time,⟨?_,b.smooth,b.equation,b.periods⟩,v,?_,?_⟩
  · intro s hs y hy
    let z := push R (event s y)
    have hv : ‖V z - planeLift U z‖ ≤ ε^2 := b.small s hs y hy
    have hw : ‖planeLift U z - rest‖ ≤ L*ε :=
      g.state _ (interior_point he (hr.below b.time s hs y hy))
    rw [Metric.mem_closedBall,dist_eq_norm]
    have tri := dist_triangle (V z) (planeLift U z) rest
    simp only [dist_eq_norm] at tri
    exact tri.trans ((add_le_add hv hw).trans hl)
  · intro s hs y hy j
    let z := push R (event s y)
    have hd := b.first s hs y hy j
    erw [Divergence.spatial,fderiv_sub ((b.smooth s hs y hy).differentiableAt (by decide))
      ((v.smooth s hs y hy).differentiableAt (by decide)),ContinuousLinearMap.sub_apply] at hd
    change ‖Divergence.spatial V z j - Divergence.spatial (planeLift U) z j‖ ≤ ε^2 at hd
    refine le_trans ?_ (enlarge he he' B τ (clock z))
    have hh := (norm_add_le (Divergence.spatial V z j - Divergence.spatial (planeLift U) z j)
      (Divergence.spatial (planeLift U) z j)).trans (add_le_add hd (grad s hs y hy j))
    rwa [sub_add_cancel] at hh
  · intro s hs y hy j
    exact (grad s hs y hy j).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (enlarge he he' B τ _))

theorem nearby_uniform (hc : 0 < c) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε^2+L*ε ≤ c := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ε^2+L*ε < c := by
    apply (show Continuous (fun ε : ℝ => ε^2+L*ε) by
      fun_prop).continuousAt.eventually_lt continuousAt_const
    simpa using hc
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε he h₁ h₂
  exact ⟨he,le_of_lt h₂,h₁.le⟩

theorem zero_order (hr : 0 < r) :
    ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {R θ V}, Interior ε T R → Bootstrap ε R θ V (planeLift U) →
      IntegrableOn (square R 0 (V-planeLift U)) cylinder →
      IntegrableOn (square R θ (V-planeLift U)) cylinder ∧
      normSq R θ (V-planeLift U) ≤ A*(ε^p)⁻¹*normSq R 0 (V-planeLift U) := by
  obtain ⟨B,m,L,n,hB,_,_,h⟩ := regular_reference 0 hr
  obtain ⟨c,hc,Q,hQ,hb⟩ := closed_ball
  obtain ⟨p,hp⟩ := uniform_damping (by positivity : 0 < Q*(B+1)) horizon_pos
  refine ⟨8*Q/(1/2),p,by positivity,?_⟩
  filter_upwards [h,hp,nearby_uniform hc L] with ε he power hs D C T U τ a x g R θ V hi b i0
  have nb := nearby hs.1 hs.2.1 hs.2.2 (he g) g.formation.regular hi b
  have ha := hb.along hi.toRegion b.time (majorant_continuous hs.1 _ _)
    nb.perturbed nb.background nb.left nb.right
  rw [constant_scale] at ha
  exact hb.comparison nb.perturbed (fun t ht y hy =>
    (b.smooth t ht y hy).sub (nb.background.smooth t ht y hy))
    ha (upper_time hs.1 g hi) (pow_pos hs.1 p) (power τ (time_range g)) i0

end MHDFourCusp.MHD.CartesianEnergy
end
