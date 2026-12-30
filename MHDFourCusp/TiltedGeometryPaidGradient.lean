import MHDFourCusp.TiltedGeometryPaidCoeff
import MHDFourCusp.TiltedPrimalPaidUniform
import MHDFourCusp.TiltedCurlPaidClock

/-! Physical first derivatives in the coefficient estimate follow from
the same normalized low jets as the value equation. -/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Top (lowerLapse lowerLapse_derivative)
open scoped ContDiff

theorem geometry_pulled_first (q : Chart) (F : Point → Point) (x : Point)
    (N : ℕ) (m ε U : ℝ)
    (hN : 0 < N) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    ∀ j, ‖gradient (state q ∘ F) x j‖ ≤ U := by
  intro j
  have hl : low [j] = 0 := by
    rw [low,max_eq_left]
    have hd := degree_hi [j]
    norm_num at hd
    linarith
  have h₀ := hLow [j] hN (by simp; omega)
  have hh : LowerMatrix.normalized ε ∘ state q ∘ F =
      fun y => (ε⁻¹ • inputUnits ε) ((state q ∘ F) y) :=
    funext fun y => normalized_inputUnits ε he.ne' _
  rw [hl,Real.rpow_zero,one_mul,hh,jet_linear hz (ε⁻¹ • inputUnits ε),← normalized_inputUnits ε he.ne'] at h₀
  let v := gradient (state q ∘ F) x j
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he₁
  have hb : ‖v.2.2‖ ≤ ‖ε⁻¹ • v.2.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr he.le)]
    exact le_mul_of_one_le_left (norm_nonneg _) hi
  refine (show ‖v‖ ≤ ‖LowerMatrix.normalized ε v‖ from ?_).trans h₀
  simp only [LowerMatrix.normalized,Prod.norm_def] at hb ⊢
  exact max_le_max le_rfl (max_le_max le_rfl hb)

theorem geometry_native_first (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (U L : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : DifferentiableAt ℝ g x)
    (h₀ : D dt g x = 0) (hb₀ : D db g x = 0) (h₁ : (1:ℝ)/2 ≤ g x)
    (hq : Smooth q (affineClock t d₀ g x))
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hl : ∀ i, |t x * D (dy i) g x| ≤ L)
    (hu : ∀ j, ‖gradient (state q ∘ affineClock t d₀ g) x j‖ ≤ U) :
    ∀ j, ‖gradient (state q) (affineClock t d₀ g x) j‖ ≤ (2+2*L)*U := by
  let F := affineClock t d₀ g
  let p := F x
  let ξ := gradient (state q ∘ F) x
  have hp : 0 < g x := by linarith
  have hgi : |(g x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith
  have hs (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    (state q) (state q ∘ F) ht hb (hy i) hg h₀ hb₀ hp.ne'
    (hq.packed.differentiableAt (by simp)) Filter.EventuallyEq.rfl
  have ha : gradient (state q) p none = (g x)⁻¹ • ξ none := (hs 0).1
  have hn : gradient (state q) p normalIndex = ξ normalIndex := (hs 0).2.1
  have hyi (i : Axis) : gradient (state q) p (sideIndex i) = ξ (sideIndex i) -
      (t x * D (dy i) g x / g x) • ξ none := (hs i).2.2
  have hside (i : Axis) : ‖gradient (state q) p (sideIndex i)‖ ≤ (2+2*L)*U := by
    have hl' : |t x * D (dy i) g x / g x| ≤ L*2 := by
      rw [div_eq_mul_inv,abs_mul]
      exact mul_le_mul (hl i) hgi (abs_nonneg _) hL
    rw [hyi]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add (hu _) (mul_le_mul hl' (hu none) (norm_nonneg _) (by positivity))).trans
      (by linarith only [hU])
  intro j
  change ‖gradient (state q) p j‖ ≤ _
  cases j with
  | none =>
    rw [ha,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hgi (hu none) (norm_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hU)
  | some j =>
    fin_cases j
    · change ‖gradient (state q) p normalIndex‖ ≤ _
      rw [hn]
      exact (hu _).trans (le_mul_of_one_le_left hU (by linarith))
    · exact hside 0
    · exact hside 1

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
