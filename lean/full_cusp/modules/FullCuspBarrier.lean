import FullCuspDini
import SobolevMollifier

/-! Regularizing the distance to the past.

The convolution is centered at an inward displacement of each point.
Every sample is therefore strictly inside the time interval, even for
points on its boundary. We integrate a finite difference inequality,
so the original distance need not have pointwise derivatives. -/
namespace Cusp.FullBoundary.Distance.Gauge
open Set Filter MeasureTheory Cartesian
open scoped ContDiff Convolution Topology
noncomputable section

variable {n : ℕ}

private theorem average_increment {D : Space n → ℝ} (c : Continuous D)
    (b : ContDiffBump (0 : Space n)) {x v : Space n} {K : ℝ}
    (step : ∀ z ∈ Metric.ball x b.rOut, D (z-v) ≤ D z + K) :
    let φ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] D
    φ (x-v) ≤ φ x + K := by
  let f := b.normed volume
  have int (y : Space n) : Integrable (fun t => f t * D (y-t)) volume := by
    have cont : Continuous (fun t => f t * D (y-t)) :=
      b.continuous_normed.mul (c.comp (continuous_const.sub continuous_id))
    exact cont.integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.mul_right (f' := fun t => D (y-t)))
  have one : ∫ t, f t * K = K := by
    rw [integral_mul_const]
    exact (congrArg (fun r => r*K) b.integral_normed).trans (one_mul K)
  dsimp only
  rw [convolution_def,convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply,smul_eq_mul]
  calc
    _ ≤ ∫ t, f t * D (x-t) + f t * K := by
      apply integral_mono (int _) ((int _).add (b.integrable_normed.mul_const K))
      intro t
      change f t * D (x-v-t) ≤ f t * D (x-t) + f t * K
      by_cases ht : f t = 0
      · simp [ht]
      have h : t ∈ Function.support (b.normed volume) := ht
      rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at h
      have near : x-t ∈ Metric.ball x b.rOut := by
        simpa [Metric.mem_ball,dist_eq_norm] using h
      rw [sub_right_comm,← mul_add]
      exact mul_le_mul_of_nonneg_left (step _ near) (b.nonneg_normed _)
    _ = _ := by rw [integral_add (int _) (b.integrable_normed.mul_const K),one]

private theorem backward_derivative {φ : Space n → ℝ} (c : ContDiff ℝ 1 φ)
    (x w : Space n) (K : ℝ)
    (step : ∀ᶠ s in 𝓝[>] (0:ℝ), φ (x - s • w) ≤ φ x + s*K) :
    -K ≤ fderiv ℝ φ x w := by
  have line : HasDerivAt (fun s : ℝ => x - s • w) (-w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_sub x
  have deriv := ((c.differentiable le_rfl x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    line (by simp)).tendsto_slope_zero_right
  rw [map_neg] at deriv
  apply neg_le.mp
  apply le_of_tendsto deriv
  filter_upwards [step,self_mem_nhdsWithin] with s hs hs₀
  have pos : 0 < s := hs₀
  simp only [Function.comp_apply,zero_add,zero_smul,sub_zero,smul_eq_mul]
  apply (inv_mul_le_iff₀ pos).mpr
  linarith only [hs]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Problem n E} {d : Development P} {p : Space n} {h : Distance d p} (u : Gauge h)

include u in
theorem smooth_barrier : ∃ φ : Space n → ℝ, ContDiff ℝ 1 φ ∧
    (∀ q, time n q ∈ Icc 0 (time n p) → |φ q - h.D q| ≤ u.c/4) ∧
    ∀ q, time n q ∈ Icc 0 (time n p) → h.D q + u.c < h.r →
      ∀ w ∈ P.B (d.sol q), -(h.L * (h.D q + u.c/2)) ≤ fderiv ℝ φ q w := by
  have width : 0 < u.τ/4 := by linarith only [u.length_pos]
  let b : ContDiffBump (0 : Space n) := ⟨(u.τ/4)/2,u.τ/4,half_pos width,half_lt_self width⟩
  let ψ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] h.D
  have reg : ContDiff ℝ 1 ψ :=
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (f := b.normed volume) b.hasCompactSupport_normed b.contDiff_normed h.cont.locallyIntegrable
  have affine : ContDiff ℝ 1 u.move :=
    contDiff_id.add ((contDiff_const.mul (contDiff_const.sub (time n).contDiff)).smul contDiff_const)
  have smooth := reg.comp affine
  refine ⟨ψ ∘ u.move,smooth,?_,?_⟩
  · intro q hq
    rw [← Real.dist_eq]
    apply dist_convolution_le (by linarith only [u.room]) b.support_normed_eq.subset
      b.nonneg_normed b.integral_normed h.cont.aestronglyMeasurable
    intro z hz
    have radius : dist z (u.move q) < u.τ/4 := hz
    obtain ⟨inside,close⟩ := u.internal hq (by linarith only [radius,width] :
      dist z (u.move q) < u.τ/2)
    rw [dist_comm]
    exact (h.lip q hq z (Ioo_subset_Icc_self inside)).trans
      ((mul_le_mul_of_nonneg_left close h.pos.le).trans u.small)
  · intro q hq room w hw
    apply backward_derivative smooth
    have unit := h.unit q hq (by linarith only [room,u.room]) w hw
    have short : ∀ᶠ s in 𝓝[>] (0:ℝ), s * ‖u.adjust w‖ < u.τ/4 := by
      have c : Continuous (fun s : ℝ => s * ‖u.adjust w‖) := continuous_id.mul continuous_const
      exact (c.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))).eventually
        (gt_mem_nhds (by simpa only [zero_mul] using width))
    filter_upwards [short,self_mem_nhdsWithin] with s hs hs₀
    rw [Function.comp_apply,Function.comp_apply,u.parallel q unit s]
    exact average_increment h.cont b fun _ hz =>
      u.increment hq room hw hz (le_of_lt hs₀) hs

end
end Cusp.FullBoundary.Distance.Gauge

#print axioms Cusp.FullBoundary.Distance.Gauge.smooth_barrier
