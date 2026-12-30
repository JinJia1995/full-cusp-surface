import MHDFourCusp.TiltedMovingAngular
import MHDFourCusp.TiltedContactPlacement
import MHDFourCusp.TiltedJointEntrySource

/-!
# The actual Cauchy comparison gives the angular C¹⁰ estimates

The comparison of order thirteen is already part of the measured
entrance, independently of the later choice of high order. Its
position component is used on exactly the chosen subcell. Absolute
time and longitudinal position are compared with the plane solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Source Budget)
open scoped ContDiff

/-- The zeroth value uses the motion of the selected pressure label.
At strictly positive order, only the physical graph is differentiated. -/
theorem pressure_graph_comparison {ε τ x : ℝ} (he : ε ∈ Ioo 0 1)
    {S P : Angles → ℝ}
    (time : ∀ z, 0 < S z ∧ S z ≤ 2*ε^50)
    (place : ∀ z, |P z-x| ≤ ε^24)
    (der : ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      ‖iteratedFDeriv ℝ j S z‖ ≤ ε^16 ∧ ‖iteratedFDeriv ℝ j P z‖ ≤ ε^16)
    (z : Angles) (j : ℕ) (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (fun y => τ-ε^50+S y-τ) z‖ ≤ ε^16 ∧
    ‖iteratedFDeriv ℝ j (fun y => P y-x) z‖ ≤ ε^16 := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.norm_eq_abs]
    have rate : |τ-ε^50+S z-τ| ≤ ε^50 := by
      obtain ⟨pos,bound⟩ := time z
      apply abs_le.mpr
      constructor <;> linarith only [pos,bound]
    exact ⟨rate.trans (pow_le_pow_of_le_one he.1.le he.2.le (by decide)),
      (place z).trans (pow_le_pow_of_le_one he.1.le he.2.le (by decide))⟩
  | succ j =>
    have eq : fderiv ℝ (fun y => τ-ε^50+S y-τ) = fderiv ℝ S := by
      funext a
      rw [fderiv_sub_const,fderiv_const_add]
    have eq' : fderiv ℝ (fun y => P y-x) = fderiv ℝ P := by
      funext a
      rw [fderiv_sub_const]
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,eq,eq',
      norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact der z _ (Nat.succ_pos j) hj

/-- Sum of the suprema of the multilinear norms. Both ranges are
bounded above at all eleven orders by the pointwise estimates. -/
theorem sum_comparison :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {U V : Angles → ℝ},
      (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
        ‖iteratedFDeriv ℝ j U z‖ ≤ ε^16 ∧ ‖iteratedFDeriv ℝ j V z‖ ≤ ε^16) →
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j U z‖) +
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j V z‖) ≤ ε^2 := by
  have small : ∀ᶠ ε : ℝ in 𝓝 0, 22*ε^14 < 1 :=
    (show ContinuousAt (fun t : ℝ => 22*t^14) 0 by fun_prop).eventually_lt continuousAt_const
      (by simp)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with ε fee
  intro U V bounds
  have one (W : Angles → ℝ) (h : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
      ‖iteratedFDeriv ℝ j W z‖ ≤ ε^16) :
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j W z‖) ≤ 11*ε^16 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 11, ε^16 := by
        apply Finset.sum_le_sum
        intro j hj
        exact ciSup_le fun z => h z j (Finset.mem_range_succ_iff.mp hj)
      _ = 11*ε^16 := by simp
  apply (add_le_add (one U (fun z j hj => (bounds z j hj).1))
    (one V (fun z j hj => (bounds z j hj).2))).trans
  rw [show 11*ε^16 + 11*ε^16 = 22*ε^14*ε^2 by ring]
  exact mul_le_of_le_one_left (sq_nonneg _) fee.le

theorem measured_angular (i : Family) (v : Budget) (ρ L M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {l b : Strip.Point 2} {d r : ℝ}
        {S : Angles → ℝ} {P : Angles → Divergence.Point}
        (h : CenteredPencil u (chart u w ρ) B.start i ε d v l b S P),
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w →
        Dilation.Measured B (chart u w ρ) w 13 L₀ →
        0 < B.start → 0 < r → Icc l b ⊆ Icc B.lo B.hi → l 0 = -r → b 0 = r →
        (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ContDiff ℝ 11 S ∧ ContDiff ℝ 10 h.label ∧
        ContDiff ℝ 10 (fun z => PressureRows.label (P z)) ∧
        ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
          ‖iteratedFDeriv ℝ j S z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j h.label z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun z => PressureRows.label (P z)) z‖ ≤ ε^16 := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i L ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  have hk : 0 < (timingData i).curvature/4 := div_pos (timingData i).curvature_pos (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    v.angular_small i hk (firstCost i L ρ M)] with ε he small solve
  intro R δ κ K H V G Y Z J Λ A W X L₀ n q n₀ B τ a x U ξ u w l b d r S P h cell low
    started hr sub left right lo up
  have src := (cell.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  have start := left_mem_Icc.mpr B.time
  refine solve h started hr left right lo up src rfl
    (fun y => (cell.points B.start start y (sub y.property)).first)
    Regional.planeProj Regional.planeProj_trans w.Φ ?_
  intro y
  obtain ⟨p,hp⟩ := low.comparison _ start y (sub y.property)
  exact ⟨p,fun α hα => hp.position α (hα.trans (by decide))⟩

#print axioms pressure_graph_comparison
#print axioms sum_comparison
#print axioms measured_angular
end MHDFourCusp.Terminal.EntranceCell
end
