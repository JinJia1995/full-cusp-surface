import MHDFourCusp.HighCauchy
import MHDFourCusp.TiltedJointEntryEnergy

/-!
# A fixed normalized compact set and the multiplier on the actual entrance

Only the state and the tilt have to remain in the spectral neighborhood.
The spacing may approach zero. The order-one estimate on the physical
residual is used as a quadratic estimate before dividing it by ε.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open MHDFourCusp.Terminal.EntranceCell
  (rangeSet neighborhood firstCost branch)
open MHDFourCusp.Terminal.EntranceCell.OrderChoice (Setup)
open PressureRows (Chart)
open LowerMatrix (normalized)
open scoped ContDiff

def stateRadius : ℝ := max (‖MHD.rest‖ + 2) 2

/-- Uniform tests at amplitude one are the tests for every physically
scaled branch. The constant is chosen before any pressure order. -/
theorem fixed_region (p : Setup) (i : Family) :
    let e := (MHDFourCusp.Terminal.fixedSelection i).e
    let K := rangeSet (p.κ i) stateRadius
    NormalRows.Region (symbols e) K (neighborhood (p.κ i)) ∧
      (∀ z ∈ K, z.1 ∈ Ω) ∧
      ∃ M H : ℝ, StripNorm.UniformTest (symbols e) Top.form K M H := by
  have h := (p.spectral i).toRadius.region zero_lt_one stateRadius
  have eq : branch i 1 = (MHDFourCusp.Terminal.fixedSelection i).e := by
    simp [branch,PressureRows.Eigen.scaled]
  rw [eq] at h
  exact h

variable {ε κ D : ℝ} {q : Chart} {x : Point}

theorem normalized_ball {z : Q} (he : ε ∈ Ioc 0 1) (hκ : ε^4 ≤ κ/2)
    (hJ : z.2.1.1 ∈ Ioc 0 1)
    (near : dist (z.1,z.2.1.2) (MHD.rest,0) ≤ κ/2)
    (size : dist (z.1,z.2.1.2) (MHD.rest,0) ≤ 1)
    (res : ‖z.2.2‖ ≤ D*ε^2) (small : D*ε ≤ 1) :
    Metric.closedBall (normalized ε z) (ε^4) ⊆ rangeSet κ stateRadius := by
  have he4 := pow_le_one₀ he.1.le he.2 (n := 4)
  rw [Prod.dist_eq,max_le_iff,dist_zero_right] at size
  have hv : ‖ε⁻¹ • z.2.2‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he.1),inv_mul_le_iff₀ he.1,mul_one]
    exact res.trans ((show D*ε^2 = D*ε*ε by ring).trans_le
      (mul_le_of_le_one_left he.1.le small))
  have hu : ‖z.1‖ ≤ ‖MHD.rest‖ + 1 := by
    have hh := norm_sub_norm_le z.1 MHD.rest
    rw [← dist_eq_norm] at hh
    linarith only [hh,size.1]
  have hn : ‖normalized ε z‖ ≤ ‖MHD.rest‖ + 1 := by
    have hh : (1:ℝ) ≤ ‖MHD.rest‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    rw [normalized,Prod.norm_def,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hJ.1]
    exact max_le hu (max_le (max_le (hJ.2.trans hh) (size.2.trans hh)) (hv.trans hh))
  intro y hy
  have hd := Metric.mem_closedBall.mp hy
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    refine le_trans ?_ (le_max_left _ _)
    have hh := norm_sub_norm_le y (normalized ε z)
    rw [← dist_eq_norm] at hh
    linarith only [hh,hn,hd,he4]
  · change dist (y.1,y.2.1.2) (MHD.rest,0) ≤ κ
    have h : dist (y.1,y.2.1.2) (z.1,z.2.1.2) ≤ ε^4 := by
      rw [Prod.dist_eq,max_le_iff]
      rw [Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff,Prod.dist_eq,max_le_iff] at hd
      exact ⟨hd.1,hd.2.1.2⟩
    exact (dist_triangle _ (z.1,z.2.1.2) _).trans
      ((add_le_add (h.trans hκ) near).trans_eq (add_halves κ))

/-- All three physical speeds and both slopes are controlled in a
single neighborhood, independently of the clock and of the word. -/
theorem static_threshold (p : Setup) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (i : Family) (q : Chart) (x : Point),
      q.Valid x → q.J x ≤ 1 →
      dist (q.args x) (MHD.rest,0) ≤ firstCost i p.L p.ρ (p.M i) * ε →
      SmallCoefficient.Low q x ε p.J →
      dist (q.U x) MHD.rest ≤ r/2 ∧ ‖(state q x).2.1.2‖ ≤ 1/2 ∧
      (∀ j, PressureEnergy.axis (q.U x) j ≤ 7/4) ∧
      Metric.closedBall (normalized ε (state q x)) (ε^4) ⊆ rangeSet (p.κ i) stateRadius := by
  obtain ⟨R,hR,_,speed⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  apply eventually_all.mpr
  intro i
  let a := firstCost i p.L p.ρ (p.M i)
  have hk := (p.spectral i).pos
  have h₀ : 0 < min (min (r/2) (1/2)) (min R (p.κ i/2)) :=
    lt_min (lt_min (half_pos hr) (by norm_num)) (lt_min hR (half_pos hk))
  have hA : ∀ᶠ ε : ℝ in 𝓝 0, a*ε < min (min (r/2) (1/2)) (min R (p.κ i/2)) :=
    (show ContinuousAt (fun e : ℝ => a*e) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using h₀)
  have hJ : ∀ᶠ ε : ℝ in 𝓝 0, p.J*ε < 1 :=
    (show ContinuousAt (fun e : ℝ => p.J*e) 0 by fun_prop).eventually_lt continuousAt_const
      (by simp)
  have hK : ∀ᶠ ε : ℝ in 𝓝 0, ε^4 < p.κ i/2 :=
    (show ContinuousAt (fun e : ℝ => e^4) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using half_pos hk)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hA.filter_mono nhdsWithin_le_nhds,
    hJ.filter_mono nhdsWithin_le_nhds,hK.filter_mono nhdsWithin_le_nhds]
    with ε he hsmall hj hκ
  intro q x h cap near jet
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hsmall
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h1
  obtain ⟨h5,h6⟩ := lt_min_iff.mp h2
  have hnorm : dist (q.U x) MHD.rest ≤ a*ε ∧ ‖(state q x).2.1.2‖ ≤ a*ε := by
    rw [Prod.dist_eq,max_le_iff,dist_zero_right] at near
    exact near
  exact ⟨hnorm.1.trans h3.le,hnorm.2.trans h4.le,
    fun j => (speed _ (Metric.mem_closedBall.mpr (hnorm.1.trans h5.le)) j).le,
    normalized_ball he hκ.le ⟨h.positive,cap⟩ (near.trans h6.le)
      (near.trans (h4.le.trans (by norm_num))) jet.residual hj.le⟩

/-- Nonzero kernel supplied by the same pressure normalization, including
the cases where the physical polarization is small. -/
theorem graph_multiplier {G L H c Λ ν₀ Δ : ℝ} {cut : ℝ → ℝ}
    (he : ε ∈ Ioc 0 1) (valid : q.Valid x)
    (speed : ∀ j, PressureEnergy.axis (q.U x) j ≤ 7/4)
    (slope : ‖(state q x).2.1.2‖ ≤ 1/2)
    (plan : LowerMatrix.Plan G L H c Λ ν₀ Δ)
    (prof : LowerMatrix.Profile cut (Δ*ε^2)) :
    let f := (PressureEnergy.Solution.graph q cut (ν₀/ε)).fields
    |f.m x| * PressureEnergy.bound (f.U x) (f.K x) (f.Λ x) ≤ 1/2 := by
  intro f
  have nz : (q.frame x).R ≠ 0 := by
    intro eq
    have hn := valid.base.normalized
    rw [eq,map_zero] at hn
    exact zero_ne_one hn
  have hk (j : PressureRows.Axis) : |f.K x j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (state q x).2.1.2 j).trans (slope.trans (by norm_num))
  exact PressureEnergy.small_cutoff valid.ambient (fun j => (speed j).trans (by norm_num))
    hk nz valid.base.eigen (div_pos plan.strength he.1).le (prof.bound _)
    (plan.scale_small he.1 he.2)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.fixed_region
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.normalized_ball
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.static_threshold
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.graph_multiplier
