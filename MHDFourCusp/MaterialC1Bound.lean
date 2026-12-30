import MHDFourCusp.MaterialC1Pair

/-!
# Tube estimates independent of the smoothing radius

In the frame moving with the centre, each factor of 1/r paid for
a derivative on the test cancels against the velocity increment.
This is an estimate for the divergence itself. No second solution
jet or distributional derivative of the divergence is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.Divergence.Average
open MeasureTheory Filter Set Topology
open scoped ContDiff

variable {U : Field} {p : Point} {r C Q : ℝ} {f g : Scalar}

theorem div_cont {z : Point} (reg : ContDiffAt ℝ 1 U z) : ContinuousAt (divB U) z :=
  tendsto_finset_sum _ fun i _ => D_cont (field_regular reg (mag i)) (dx i)

theorem integrable_pair (hf : Continuous f)
    (hg : ∀ y ∈ K, ContinuousAt g (sample p r y)) :
    IntegrableOn (fun y => f y*g (sample p r y)) K := by
  apply ContinuousOn.integrableOn_compact compact
  intro y hy
  exact (hf.continuousAt.mul ((hg y hy).comp
    (sample_smooth _ _).continuous.continuousAt)).continuousWithinAt

theorem pair_bound (hf : Continuous f) (hg : ∀ y ∈ K, ContinuousAt g (sample p r y))
    (size : ∀ y ∈ K, |g (sample p r y)| ≤ C) :
    |pair p r f g| ≤ (∫ y in K, |f y|)*C := by
  have h₁ := integrable_pair (p := p) (r := r) hf hg
  have h₂ := (hf.abs.continuousOn.integrableOn_compact compact (μ := volume)).mul_const C
  rw [← Real.norm_eq_abs,pair,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae h₁.norm h₂ ?_)
  filter_upwards [ae_restrict_mem measurable] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (size y hy) (abs_nonneg _)

def cost (i : Fin 3) := ∫ y in K, |D (dx i) ψ y|
def fee := ∑ i, cost i

theorem fee_nonneg : 0 ≤ fee :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem moment_error (hr : 0 < r)
    (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y))
    (small : ∀ y ∈ K, |divB U (sample p r y)-divB U p| ≤ C) :
    |moment p r U-divB U p| ≤ C := by
  have diff : moment p r U-divB U p = pair p r ψ (fun z => divB U z-divB U p) := by
    rw [moment_eq hr reg,pair,pair]
    simp only [mul_sub]
    rw [integral_sub (integrable_pair test_smooth.continuous (fun y hy => div_cont (reg y hy)))
      ((test_smooth.continuous.continuousOn.integrableOn_compact compact).mul_const _),
      integral_mul_const,mass,one_mul]
  rw [diff]
  have h := pair_bound test_smooth.continuous
    (g := fun z => divB U z-divB U p) (p := p) (r := r)
    (fun y hy => (div_cont (reg y hy)).sub continuousAt_const) small
  simpa only [abs_of_nonneg (test_pos _),mass,one_mul] using h

def remainder (U : Field) (a : State) (i : Fin 3) (z : Point) :=
  (U z (v i)-a (v i))*divB U z

theorem rem_cont {z : Point} (reg : ContDiffAt ℝ 1 U z) (a : State) (i : Fin 3) :
    ContinuousAt (remainder U a i) z :=
  (((field_regular reg _).continuousAt).sub continuousAt_const).mul (div_cont reg)

theorem component (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y))
    (solves : ∀ y ∈ K, SolvesAt U (sample p r y)) (a : State) (i : Fin 3) :
    pair p r (D (dx i) ψ) (D (flow a) (field U (mag i))) =
      -pair p r (D (dx i) ψ) (fun z => ∑ j, D (dx j) (frameFlux U a j i) z) -
        pair p r (D (dx i) ψ) (remainder U a i) := by
  let g := fun z => ∑ j, D (dx j) (frameFlux U a j i) z
  have cont (y) (hy : y ∈ K) : ContinuousAt g (sample p r y) :=
    tendsto_finset_sum _ fun j _ => D_cont (frame_regular (reg y hy) a j i) (dx j)
  have h₁ := integrable_pair (dtest (dx i)).continuous cont
  have h₂ := integrable_pair (p := p) (r := r) (dtest (dx i)).continuous
    (fun y hy => rem_cont (reg y hy) a i)
  unfold pair
  rw [sub_eq_add_neg,← neg_add,← integral_add h₁ h₂,← integral_neg]
  refine setIntegral_congr_fun measurable fun y hy => ?_
  rw [frame_equation ((reg y hy).differentiableAt le_rfl) (solves y hy)]
  simp only [remainder,mul_sub,mul_neg,g]
  ring

def rate (p : Point) (r : ℝ) (U : Field) :=
  -r⁻¹ * ∑ i : Fin 3, pair p r (D (dx i) ψ) (D (flow (U p)) (field U (mag i)))

theorem rate_bound (hr : 0 < r) (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y))
    (solves : ∀ y ∈ K, SolvesAt U (sample p r y))
    (speed : ∀ y ∈ K, ∀ i : Fin 3, |U (sample p r y) (v i)-U p (v i)| ≤ C*r)
    (small : ∀ y ∈ K, |divB U (sample p r y)| ≤ Q) :
    |rate p r U| ≤ fee*C*Q := by
  let a := U p
  let E := fun i => pair p r (D (dx i) ψ) (remainder U a i)
  have reduce : rate p r U = r⁻¹ * ∑ i, E i := by
    simp only [rate,component reg solves,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      pair_cancel hr reg,E,a]
    ring
  have bound (i) : |E i| ≤ cost i*(C*r*Q) := by
    refine pair_bound (dtest _).continuous (fun y hy => rem_cont (reg y hy) _ _) ?_
    intro y hy
    rw [remainder,abs_mul]
    exact mul_le_mul (speed y hy i) (small y hy) (abs_nonneg _)
      ((abs_nonneg _).trans (speed y hy i))
  rw [reduce,abs_mul,abs_inv,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => bound i))) (inv_nonneg.mpr hr.le)).trans
  rw [← Finset.sum_mul, fee]
  exact le_of_eq (by field_simp; ring)

end MHDFourCusp.MHD.Divergence.Average
end
#print axioms MHDFourCusp.MHD.Divergence.Average.rate_bound
