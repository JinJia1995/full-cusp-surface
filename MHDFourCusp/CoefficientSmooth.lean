import MHDFourCusp.EarlyInteraction
import MHDFourCusp.PlaneIntegral
import MHDFourCusp.EarlierGraphs

/-!
# Smoothness of the data entering the four plateaus

The crossing integral has a label-independent upper cutoff. This reduces
the regularity question to differentiating a smooth integrand on a fixed
compact interval. We then instantiate the localization theorem with the
actual second coefficients computed from the common initial profile.
-/

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.Linearized
open Set Filter Topology
open scoped ContDiff

theorem B_smooth (i : Family) : ContDiff ℝ ∞ (B i) := by
  unfold B
  exact (ContDiff.sum fun j _ => contDiff_const.mul (projected_smooth j)).neg

theorem initialShift_smooth (i : Family) : ContDiff ℝ ∞ (initialShift i) := by
  have hr := (fderiv ℝ (magnetosonicRow i) rest).contDiff.comp profile_smooth
  exact hr.clm_apply (contDiff_infty_iff_deriv.mp profile_smooth).2

theorem overlap_smooth (i j k : Family) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => overlap i j k p.2 p.1) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ray i p.2 p.1) :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst))
  exact ((wave_smooth j).comp hg).mul ((wave_smooth k).comp hg)

theorem amplitudeSource_smooth (i : Family) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => amplitudeSource i p.2 p.1) := by
  unfold amplitudeSource
  exact ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    contDiff_const.mul (overlap_smooth i j k)

theorem V₂_smooth (i : Family) : ContDiff ℝ ∞ (V₂ i) := by
  let f := fun p : ℝ × ℝ => amplitudeSource i p.2 p.1
  have h : V₂ i = fun a => initialShift i a + PlaneFlow.primitive f (2,a) :=
    funext fun a => (amplitude_integral i a (le_refl 2)).symm
  rw [h]
  refine (initialShift_smooth i).add (contDiff_infty.mpr fun n => ?_)
  have hf : ContDiff ℝ n f := contDiff_infty.mp (amplitudeSource_smooth i) n
  exact (PlaneFlow.smooth_primitive hf).comp (contDiff_const.prodMk contDiff_id)

theorem Q_smooth (i : Family) : ContDiff ℝ ∞ (Q i) :=
  (contDiff_const.mul (V₂_smooth i)).add
    ((contDiff_const.mul (projected_smooth i)).mul
      (contDiff_infty_iff_deriv.mp (projected_smooth i)).2)

theorem B_zero (i : Family) {a : ℝ} (ha : 1 ≤ |a|) : B i a = 0 := by
  simp [B, projected_zero _ ha]

theorem Q_zero (i : Family) {a : ℝ} (ha : 9 ≤ |a|) : Q i a = 0 := by
  simp [Q, V₂_zero i ha, projected_zero i (show 1 ≤ |a| by linarith)]

/-- The data used below contain no unspecified coefficients. -/
def timingData (i : Family) : Localization.Profile :=
  Localization.fromData initial_test i
    ((B_smooth i).of_le (by simp)) ((Q_smooth i).of_le (by simp))

@[simp] theorem timingData_c (i : Family) : (timingData i).c = i.c :=
  eigenvalue_rest i

theorem timingData_V (i : Family) (a : ℝ) :
    (timingData i).V a = genuine i rest * projected i a := rfl

theorem timingData_P (i : Family) (a : ℝ) :
    (timingData i).P a = genuine i rest * deriv (projected i) a := rfl

theorem timingData_σ (i : Family) : (timingData i).σ =
    i.τ * B i (firstLabel i) + i.τ^2 * Q i (firstLabel i) := rfl

theorem timingData_ξ (i : Family) : (timingData i).ξ =
    firstLabel i + i.τ * (genuine i rest * projected i (firstLabel i)) := rfl

open Family

/-- One common earlier graph for the four actual predictions. The only
pointwise inputs still needed here are the spacing and position errors. -/
theorem four_plateaus {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i, firstLabel i ∈ S) {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ R : ℝ → ℝ,
      PlaneRoof.Graph (fun i => (timingData i).time ε - δ) (fun i => (timingData i).position ε)
        (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε) (r/ε) R ∧
      Cauchy.Admissible (fun x _ => R x) ∧
      ∀ i t a J X, a ∈ S → 0 ≤ t → t ≤ R X →
        (timingData i).Spacing D ε t a J → (timingData i).Position D ε t a X →
        t ≤ (timingData i).time ε - δ ∧ γ * ε ≤ J :=
  Localization.four_plateaus hc hv hm (B := B) (Q := Q)
    (fun i => (B_smooth i).of_le (by simp)) (fun i => (Q_smooth i).of_le (by simp)) hD hδ

end MHDFourCusp.MHD.Linearized
end
