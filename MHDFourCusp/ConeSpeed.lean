import MHDFourCusp.Development
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A fixed upper speed for the full MHD propagation cone

In the rest frame the largest coordinate speed is bounded by √3.
We prove a state-dependent quadratic-form estimate before choosing
the neighborhood of the reference state. The argument uses all eight
components. In particular it does not replace the propagation cone by
the speed of the family undergoing compression.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD.ConeSpeed

open Cusp Cusp.FullBoundary Filter Set Topology
open scoped ContDiff
noncomputable section

/-- Young's inequality with a positive time weight c and a speed a. -/
theorem young {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x y : ℝ) :
    |2 * x * y| ≤ a * (c⁻¹ * x ^ 2) + a⁻¹ * (c * y ^ 2) := by
  rw [abs_le]
  constructor
  · field_simp
    rw [div_le_iff₀ (mul_pos hc ha)]
    linarith only [sq_nonneg (a * x + c * y)]
  · field_simp
    rw [le_div_iff₀ (mul_pos hc ha)]
    linarith only [sq_nonneg (a * x - c * y)]

/-- For a fixed coordinate j, keep the two minors involving j and
discard the remaining nonnegative square in Lagrange's identity. -/
theorem magnetic_minors (B V : Fin 3 → ℝ) (j : Fin 3) :
    ∑ i, (B i * V j - B j * V i) ^ 2 ≤ (∑ i, B i ^ 2) * ∑ i, V i ^ 2 := by
  have h := sq_nonneg (B 0 * V 0 + B 1 * V 1 + B 2 * V 2)
  fin_cases j <;> simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk]
  · linarith only [h, sq_nonneg (B 1 * V 2 - B 2 * V 1)]
  · linarith only [h, sq_nonneg (B 0 * V 2 - B 2 * V 0)]
  · linarith only [h, sq_nonneg (B 0 * V 1 - B 1 * V 0)]

def magneticSize (u : State) : ℝ := ∑ i : Fin 3, u (mag i) ^ 2

def velocitySize (z : State) : ℝ := ∑ i : Fin 3, z (v i) ^ 2

def minor (u z : State) (j i : Fin 3) : ℝ :=
  u (mag i) * z (v j) - u (mag j) * z (v i)

theorem metric_eq (u z : State) :
    metric u z z = (gamma * u p)⁻¹ * z p ^ 2 + rho u * velocitySize z +
      magneticSize z + z S ^ 2 := by
  rw [metric_blocks, velocitySize, magneticSize, Finset.mul_sum]
  simp only [sq, add_assoc]

/-- The magnetic couplings form antisymmetric minors. Expanding the
total pressure and both magnetic terms is essential for this bound. -/
theorem flux_eq (j : Fin 3) {u : State} (hu : u ∈ Ω) (z : State) :
    metric u (coupling j u z) z =
      2 * z p * z (v j) + ∑ i : Fin 3, 2 * z (mag i) * minor u z j i := by
  rw [coupling_flux j hu, total_apply]
  simp only [minor, Fin.sum_univ_three]
  ring

theorem minor_estimate (j : Fin 3) {u : State} (hu : u ∈ Ω) (z : State) :
    gamma * u p * z (v j) ^ 2 + ∑ i, minor u z j i ^ 2 ≤
      (gamma * u p + magneticSize u) * velocitySize z := by
  rw [add_mul]
  have hv : z (v j) ^ 2 ≤ velocitySize z :=
    Finset.single_le_sum (f := fun i => z (v i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact add_le_add (mul_le_mul_of_nonneg_left hv (mul_pos gamma_pos hu).le)
    (magnetic_minors (fun i => u (mag i)) (fun i => z (v i)) j)

/-- Direction-independent upper bound on the relative speed. -/
def speed (u : State) : ℝ := Real.sqrt ((gamma * u p + magneticSize u) / rho u)

theorem magneticSize_nonneg (u : State) : 0 ≤ magneticSize u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem speed_pos {u : State} (hu : u ∈ Ω) : 0 < speed u := by
  exact Real.sqrt_pos.mpr (div_pos
    (add_pos_of_pos_of_nonneg (mul_pos gamma_pos hu) (magneticSize_nonneg u)) (rho_pos hu))

theorem speed_square {u : State} (hu : u ∈ Ω) :
    speed u ^ 2 * rho u = gamma * u p + magneticSize u := by
  rw [speed, Real.sq_sqrt, div_mul_cancel₀ _ (rho_pos hu).ne']
  exact div_nonneg (add_nonneg (mul_pos gamma_pos hu).le (magneticSize_nonneg u)) (rho_pos hu).le

theorem coupling_bound (j : Fin 3) {u : State} (hu : u ∈ Ω) (z : State) :
    |metric u (coupling j u z) z| ≤ speed u * metric u z z := by
  have ha := speed_pos hu
  have hP := young ha (mul_pos gamma_pos (show 0 < u p from hu)) (z p) (z (v j))
  have hB :
      |∑ i, 2 * z (mag i) * minor u z j i| ≤
      speed u * magneticSize z + (speed u)⁻¹ * ∑ i, minor u z j i ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [magneticSize, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [inv_one, one_mul] using young ha zero_lt_one (z (mag i)) (minor u z j i)
  have hV := mul_le_mul_of_nonneg_left (minor_estimate j hu z) (inv_pos.mpr ha).le
  rw [← speed_square hu, sq (speed u), mul_assoc (speed u) (speed u) (rho u),
    mul_assoc (speed u) (speed u * rho u) (velocitySize z), inv_mul_cancel_left₀ ha.ne'] at hV
  rw [flux_eq j hu, metric_eq]
  apply (abs_add_le _ _).trans
  linarith only [hP, hB, hV, mul_nonneg ha.le (sq_nonneg (z S))]

theorem metric_nonneg {u : State} (hu : u ∈ Ω) (z : State) : 0 ≤ metric u z z := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (metric_pos hu z hz).le

theorem symbol_bound (j : Fin 3) {u : State} (hu : u ∈ Ω) (z : State) :
    |metric u (symbol j u z) z| ≤ (|u (v j)| + speed u) * metric u z z := by
  have he : metric u (symbol j u z) z =
      u (v j) * metric u z z + metric u (coupling j u z) z := by
    simp only [symbol, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul]
  rw [he, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (metric_nonneg hu z)]
  exact add_le_add le_rfl (coupling_bound j hu z)

@[simp] theorem speed_rest : speed rest = Real.sqrt 3 := by
  norm_num [speed, magneticSize, Fin.sum_univ_three, gamma]

theorem speed_margin : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt (by norm_num) (by norm_num)]
  norm_num

theorem rest_bound (j : Fin 3) (z : State) :
    |metric rest (symbol j rest z) z| ≤ 7 / 4 * metric rest z z := by
  apply (symbol_bound j rest_oblique.1 z).trans
  exact mul_le_mul_of_nonneg_right (by simpa using speed_margin.le)
    (metric_nonneg rest_oblique.1 z)

theorem speed_continuous {u : State} (hu : u ∈ Ω) : ContinuousAt speed u := by
  have hB : ContDiffAt ℝ ∞ magneticSize u :=
    ContDiffAt.sum (fun i _ => (coord_smooth (mag i) u).pow 2)
  exact (((continuousAt_const.mul (coord_smooth p u).continuousAt).add hB.continuousAt).div
    (rho_smooth hu).continuousAt (rho_pos hu).ne').sqrt

/-- A closed ball can be selected first. This also gives a compact
state set for estimates on any smaller open neighborhood. -/
theorem closed_ball_speed {M : ℝ} (hM : Real.sqrt 3 < M) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      ∀ u ∈ Metric.closedBall rest r, ∀ j : Fin 3, |u (v j)| + speed u < M := by
  have hv : ∀ᶠ u in 𝓝 rest, ∀ j : Fin 3, |u (v j)| + speed u < M := by
    apply eventually_all.mpr
    intro j
    apply ((coord_smooth (v j) rest).continuousAt.abs.add
      (speed_continuous rest_oblique.1)).eventually_lt continuousAt_const
    simpa using hM
  have ho : ∀ᶠ u in 𝓝 rest, u ∈ oblique := oblique_open.mem_nhds rest_oblique
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (ho.and hv)
  exact ⟨r,hr,fun _ hu => (h hu).1,fun _ hu => (h hu).2⟩

theorem fluxForm_eq (W : Set State) (g : Cauchy.Datum) (j : Fin 3) (u z w : State) :
    fluxForm (Cauchy.problem W g) metric j u z w = metric u (symbol j u z) w := by
  cases j using Fin.cases <;> rfl

/-- The neighborhood is fixed independently of the spatial datum g. -/
theorem common_bound {W : Set State} {M : ℝ} (safe : W ⊆ oblique)
    (hv : ∀ u ∈ W, ∀ j : Fin 3, |u (v j)| + speed u < M) (g : Cauchy.Datum) :
    SpeedBound (Cauchy.problem W g) metric W M := by
  intro j u hu z
  rw [fluxForm_eq]
  exact (symbol_bound j (safe hu).1 z).trans
    (mul_le_mul_of_nonneg_right (hv u hu j).le (metric_nonneg (safe hu).1 z))

/-- The time component of a physical ray is one. With the supremum norm
of the upstream spacetime coordinates the same bound controls convex
combinations of all Rayleigh velocities. -/
theorem propagation_bound {W : Set State} {g : Cauchy.Datum} {M : ℝ}
    (hw : IsOpen W) (safe : W ⊆ oblique) (hm : 1 ≤ M)
    (hs : SpeedBound (Cauchy.problem W g) metric W M)
    {u : State} (hu : u ∈ W) {w : Cartesian.Space 2} (hw' : w ∈ (Cauchy.problem W g).B u) :
    ‖w‖ ≤ M := by
  have sys : Branch.Symmetric (Cauchy.problem W g).A (Cauchy.problem W g).D metric
      (Cauchy.problem W g).Ω := symmetric_on hw (fun _ h => (safe h).1)
  exact contains_propagation sys (Set.Subset.refl W) hm hs u hu hw'

theorem ball_propagation {M : ℝ} (hM : Real.sqrt 3 < M) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      ∀ g : Cauchy.Datum,
        SpeedBound (Cauchy.problem (Metric.ball rest r) g) metric (Metric.ball rest r) M ∧
        ∀ u ∈ Metric.ball rest r, ∀ w ∈ (Cauchy.problem (Metric.ball rest r) g).B u,
          ‖w‖ ≤ M := by
  obtain ⟨r, hr, hs, hv⟩ := closed_ball_speed hM
  have h1 : 1 ≤ M := by
    apply le_trans _ hM.le
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have safe : Metric.ball rest r ⊆ oblique := Metric.ball_subset_closedBall.trans hs
  refine ⟨r,hr,hs,fun g => ?_⟩
  have hb := common_bound safe (fun u hu => hv u (Metric.ball_subset_closedBall hu)) g
  exact ⟨hb,fun _ hu _ hw =>
    propagation_bound Metric.isOpen_ball safe h1 hb hu hw⟩

/-- A common strict speed below two for the full, nonsimple MHD datum. -/
theorem fixed_MHD_cone :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      1 ≤ (7 / 4 : ℝ) ∧ (7 / 4 : ℝ) < 2 ∧
      ∀ g : Cauchy.Datum,
        SpeedBound (Cauchy.problem (Metric.ball rest r) g) metric (Metric.ball rest r) (7 / 4) ∧
        ∀ u ∈ Metric.ball rest r, ∀ w ∈ (Cauchy.problem (Metric.ball rest r) g).B u,
          ‖w‖ ≤ 7 / 4 := by
  obtain ⟨r,hr,hs,h⟩ := ball_propagation speed_margin
  exact ⟨r, hr, hs, by norm_num, by norm_num, h⟩

/-- In direction y₂ the field at rest is purely tangential. This test
variation attains the upper bound √3, so a uniform speed valid in every
direction cannot be chosen from the longitudinal spectrum alone. -/
def testColumn : State :=
  primitive 1 (fun j => if j = 2 then Real.sqrt 3 else 0)
    (fun j => if j = 2 then 0 else 1) 0

theorem test_energy : metric rest testColumn testColumn = 6 := by
  rw [metric_eq]
  norm_num [testColumn, velocitySize, magneticSize, gamma, Fin.sum_univ_three,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem test_flux :
    metric rest (symbol 2 rest testColumn) testColumn = 6 * Real.sqrt 3 := by
  simp only [symbol, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul, rest_v, zero_mul, zero_add]
  rw [flux_eq _ rest_oblique.1]
  norm_num [testColumn, Fin.sum_univ_three, minor, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  ring

theorem necessary_speed {M : ℝ} {W : Set State} {g : Cauchy.Datum}
    (hr : rest ∈ W) (h : SpeedBound (Cauchy.problem W g) metric W M) :
    Real.sqrt 3 ≤ M := by
  have he := h 2 _ hr testColumn
  rw [fluxForm_eq, test_flux, test_energy] at he
  linarith only [(le_abs_self _).trans he]

end
end MHDFourCusp.MHD.ConeSpeed

