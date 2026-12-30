import MHDFourCusp.TiltedCollarSample

/-! The full side-ray input, without any assumed post-entry graph.
The order-zero budget can be recovered from the entrance state and
positive words, separately from the high-order transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart Eigen Args D)
open scoped ContDiff

variable {q : Chart} {y : Strip.Point 2} {N : ℕ}
  {A ε t₀ κ : ℝ} {K : Set Args}

def PositiveCylinder (q : Chart) (y : Strip.Point 2) (N : ℕ) (A ε t₀ : ℝ) : Prop :=
  ∀ t ∈ spanTime t₀ ε, ∀ x ∈ cross (center q y t₀) ε,
    let p := phys y t x
    ContDiffAt ℝ ∞ q.u p ∧ (∀ᶠ w in 𝓝 p, Divergence.SolvesAt q.u w) ∧
    ∀ β : Word, 0 < β.length → β.length ≤ N+1 → ‖jet β q.u p‖ ≤ A/ε^(8*β.length)

theorem PositiveCylinder.include_zero (h : PositiveCylinder q y N A ε t₀)
    (he : ε ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) (hκ : 0 < κ)
    (args : dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ κ/2) :
    Cylinder q y N (‖MHD.rest‖+κ+7*A) ε t₀ := by
  have he₀ := he.1
  intro t ht x hx
  obtain ⟨smooth,field,words⟩ := h t ht x hx
  refine ⟨smooth,field,?_⟩
  intro β hβ
  by_cases pos : 0 < β.length
  · exact (words β pos hβ).trans (div_le_div_of_nonneg_right
      (by linarith only [hκ,hA,norm_nonneg MHD.rest]) (by positivity))
  have empty : β = [] := List.length_eq_zero_iff.mp (by omega)
  subst β
  have drift : ‖q.u (phys y t x)-q.U (atLabel t₀ y)‖ ≤
      A/ε^8*(|x-center q y t₀|+6*ε^50) := by
    refine rectangle_drift (f := q.u) (y := y) (by positivity) ht hx ?_
    intro s hs z hz
    obtain ⟨reg,_,jets⟩ := h s hs z hz
    exact ⟨reg.differentiableAt (by simp),jets [none] (by decide) (by simp),
      jets [some 0] (by decide) (by simp)⟩
  have small : ‖q.u (phys y t x)-q.U (atLabel t₀ y)‖ ≤ 7*A := by
    refine drift.trans ?_
    calc
      _ ≤ A/ε^8*(7*ε^8) := mul_le_mul_of_nonneg_left (by
        linarith only [cross_iff.mp hx,pow_le_pow_of_le_one he₀.le he.2 (by decide : 8 ≤ 18),
          pow_le_pow_of_le_one he₀.le he.2 (by decide : 8 ≤ 50)]) (by positivity)
      _ = _ := by field_simp; ring
  have initial : ‖q.U (atLabel t₀ y)-MHD.rest‖ ≤ κ/2 := by
    rw [← dist_eq_norm]
    rw [Prod.dist_eq] at args
    exact (max_le_iff.mp args).1
  change ‖q.u (phys y t x)‖ ≤ (‖MHD.rest‖+κ+7*A)/ε^0
  rw [pow_zero,div_one]
  have a := norm_add_le (q.u (phys y t x)-q.U (atLabel t₀ y)) (q.U (atLabel t₀ y))
  have b := norm_add_le (q.U (atLabel t₀ y)-MHD.rest) MHD.rest
  rw [sub_add_cancel] at a b
  linarith only [a,b,small,initial,hκ]

theorem side_ray_threshold (e : Eigen) (hK : Metric.closedBall (MHD.rest,0) κ ⊆ K)
    (compact : IsCompact K)
    (spec : ∀ v ∈ K, e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (hκ : 0 < κ) (hA : 0 ≤ A) (hN : 4 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (q : Chart) (y : Strip.Point 2) (t₀ : ℝ),
        q.e = e.scaled ε → Smooth q (atLabel t₀ y) → q.J (atLabel t₀ y) ≤ 1 →
        (∀ i : Index, |D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ A) →
        dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ κ/2 →
        PositiveCylinder q y (2*N) A ε t₀ →
        ∃ c : Chart, SideRay q c y N ε t₀ C ∧
          ∀ t ∈ spanTime t₀ ε, |c.Φ (atLabel t y)-q.Φ (atLabel t₀ y)| ≤ C*ε^41 := by
  let U := ‖MHD.rest‖+κ+7*A
  have hU : A ≤ U := by unfold U; linarith only [hκ,hA,norm_nonneg MHD.rest]
  obtain ⟨B,hB,samples⟩ := sample_threshold e hK spec hκ (hA.trans hU)
  obtain ⟨D,hD,rough⟩ := uniform_side_ray hB compact (fun v hv => (spec v hv).2.2) hN
  refine ⟨max D B,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [samples,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε valid he he₁
  change 0 < ε at he
  change ε < 1 at he₁
  intro q y t₀ row entry cap first args tube
  obtain ⟨c,r,f,start,along⟩ := valid (2*N) (by omega) q y t₀ row entry cap
    (fun i => (first i).trans hU) args (tube.include_zero ⟨he,he₁.le⟩ hA hκ args)
  have ray := rough ε t₀ q c y r f start (fun t ht => (along t ht).1)
  refine ⟨c,⟨r,f,start,ray.regular,?_⟩,fun t ht =>
    (along t ht).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  intro t ht β hβ hβ'
  have hb := div_le_div_of_nonneg_right (le_max_left D B)
    (by positivity : 0 ≤ ε^(17*β.length+8))
  exact ⟨(ray.rough t ht β hβ hβ').1.trans hb,(ray.rough t ht β hβ hβ').2.trans hb⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.PositiveCylinder.include_zero
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.side_ray_threshold
