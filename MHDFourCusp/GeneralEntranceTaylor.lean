import MHDFourCusp.GeneralEntranceRate

/-!
# Extrapolation from a strictly incoming spacing to the plane tip
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff


/-- The value at t of the affine Taylor polynomial in time. Its time
derivative gains the length of the remaining interval. -/
def extrapolate (t : ℝ) (f : Commuted.Field) (q : Commuted.Point) :=
  f q + (t-q.1)*Mixed.time f q

theorem extrapolate_deriv {f : Commuted.Field} {q : Commuted.Point}
    (hf : ContDiffAt ℝ ∞ f q) (t : ℝ) :
    DifferentiableAt ℝ (extrapolate t f) q ∧
    Commuted.L (extrapolate t f) q =
      Commuted.L f q + (t-q.1)*Commuted.L (Mixed.time f) q ∧
    Mixed.time (extrapolate t f) q = (t-q.1)*Mixed.time (Mixed.time f) q := by
  have hf' : DifferentiableAt ℝ (Mixed.time f) q :=
    (Commuted.D_smooth (1,0) hf).differentiableAt (by simp)
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.add
    ((hasFDerivAt_fst.const_sub t).mul hf'.hasFDerivAt)
  refine ⟨h.differentiableAt,?_,?_⟩
  · refine (DFunLike.congr_fun h.fderiv (0,1)).trans ?_
    change Commuted.L f q + ((t-q.1)*Commuted.L (Mixed.time f) q +
      Mixed.time f q * -0) = _
    ring
  · refine (DFunLike.congr_fun h.fderiv (1,0)).trans ?_
    change Mixed.time f q + ((t-q.1)*Mixed.time (Mixed.time f) q +
      Mixed.time f q * -1) = _
    ring

theorem affine_trace {f : Commuted.Field} {a t D : ℝ}
    (lim : Tendsto (fun s => f (s,a)) (𝓝[<] t) (𝓝 0))
    (ht : ∀ᶠ s in 𝓝[<] t, |Mixed.time f (s,a)| ≤ D) :
    Tendsto (fun s => extrapolate t f (s,a)) (𝓝[<] t) (𝓝 0) := by
  have h : Tendsto (fun s => (t-s)*Mixed.time f (s,a)) (𝓝[<] t) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => |t-s| * D)
    · filter_upwards [ht] with s hs
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    · have l : Tendsto (fun s => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x := t)).sub l).abs.mul_const D
  simpa only [extrapolate,add_zero] using lim.add h

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.extrapolate_deriv
#print axioms MHDFourCusp.MHD.General.Entry.affine_trace
