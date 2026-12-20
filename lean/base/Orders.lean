import Spatial

/-!
# Sums of weighted spatial integrals

The letter β denotes a fixed exponent for each derivative index.
The energy of the lower orders has no derivative loss from differentiating
the weights. We keep the derivative of the top weights in Energy.lean.
-/
open Set MeasureTheory
namespace Cusp.Orders
open Spatial Spatial.Density
noncomputable section
variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {a b t : ℝ} {ι : Type*}

def combine (S : Finset ι) (β : ι → ℝ) (r : ℝ) (f : ι → Z → ℝ) (z : Z) :=
  ∑ i ∈ S, r ^ (2 * β i) * f i z

def weighted (S : Finset ι) (β : ι → ℝ) (r : ℝ) (f : ι → ℝ) :=
  ∑ i ∈ S, r ^ (2 * β i) * f i

variable (m : Measure Z) [IsFiniteMeasure m]

omit [TopologicalSpace Z] [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m] in
theorem int_combine (S : Finset ι) (β : ι → ℝ) (r : ℝ) {f : ι → Z → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) m) :
    Integrable (combine S β r f) m :=
  integrable_finset_sum S fun i hi => (hf i hi).const_mul (r ^ (2 * β i))

omit [TopologicalSpace Z] [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m] in
theorem integral_combine (S : Finset ι) (β : ι → ℝ) (r : ℝ) {f : ι → Z → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) m) :
    (∫ z, combine S β r f z ∂m) = weighted S β r (fun i => ∫ z, f i z ∂m) := by
  unfold combine weighted
  rw [integral_finset_sum S (fun i hi => (hf i hi).const_mul (r ^ (2 * β i)))]
  simp only [integral_const_mul]

def energy (S : Finset ι) (β : ι → ℝ) (μ : ℝ → ℝ) (f : ι → Density Z a b) (t : ℝ) :=
  weighted S β (μ t) (fun i => mass m (f i) t)

variable (S : Finset ι) (β : ι → ℝ) (μ : ℝ → ℝ) (f : ι → Density Z a b)

theorem energy_cont (hμ : ContinuousOn μ (Icc a b)) (hm : ∀ s ∈ Icc a b, 0 < μ s) :
    ContinuousOn (energy m S β μ f) (Icc a b) := by
  unfold energy weighted
  apply continuousOn_finset_sum
  intro i _
  exact (hμ.rpow_const (fun s hs => Or.inl (hm s hs).ne')).mul (mass_cont m (f i)).continuousOn

omit [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure m] in
theorem energy_pos (hm : 0 < μ t) (hf : ∀ i ∈ S, ∀ z, 0 ≤ (f i).val t z) :
    0 ≤ energy m S β μ f t :=
  Finset.sum_nonneg fun i hi => mul_nonneg (Real.rpow_nonneg hm.le _)
    (integral_nonneg (hf i hi))

theorem energy_identity :
    (∫ z, combine S β (μ t) (fun i => (f i).val t) z ∂m) = energy m S β μ f t :=
  integral_combine m S β (μ t) (fun i _ => int_val m (f i) t)

theorem rate_identity :
    (∫ z, combine S β (μ t) (fun i => (f i).rate t) z ∂m) =
      weighted S β (μ t) (fun i => change m (f i) t) :=
  integral_combine m S β (μ t) (fun i _ => int_rate m (f i) t)

/-- Every lower weight has nonpositive derivative. The unweighted time
derivatives on the right are obtained by differentiating under the integral. -/
theorem low_derivative {q : ℝ} (ht : t ∈ Ico a b) (hm : 0 < μ t)
    (hd : HasDerivWithinAt μ q (Ici t) t) (hq : q ≤ 0)
    (hβ : ∀ i ∈ S, 0 ≤ β i) (hf : ∀ i ∈ S, ∀ z, 0 ≤ (f i).val t z) :
    ∃ L', HasDerivWithinAt (energy m S β μ f) L' (Ici t) t ∧
      L' ≤ ∫ z, combine S β (μ t) (fun i => (f i).rate t) z ∂m := by
  refine ⟨_, Differentiation.weighted_sum_right S β (fun i => mass m (f i))
    (fun i => change m (f i) t) hm hd (fun i _ => mass_right m (f i) ht), ?_⟩
  rw [rate_identity]
  apply Finset.sum_le_sum
  intro i hi
  have hw := Real.rpow_nonneg hm.le (2 * β i)
  have he : 0 ≤ mass m (f i) t := integral_nonneg (hf i hi)
  have hq' := div_nonneg (neg_nonneg.mpr hq) hm.le
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (hβ i hi)) hq') (mul_nonneg hw he))

end
end Cusp.Orders
