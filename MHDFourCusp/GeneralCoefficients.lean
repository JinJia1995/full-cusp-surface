import MHDFourCusp.GeneralLinearized
import MHDFourCusp.GeneralInitial
import MHDFourCusp.CoefficientSmooth

/-!
# Crossing coefficients of an arbitrary admissible perturbation

The speed bound and the support of the same physical initial perturbation
give the finite integration interval. Both correction terms in the
compression time retain the physical pressure normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General

open Set MeasureTheory Filter
open PlaneEquations (pair speedDerivative)
open scoped Topology ContDiff Interval

def overlap (b : ℝ) (φ : ℝ → State) (i j k : Family) (a s : ℝ) : ℝ :=
  wave b φ j (ray b i a s) * wave b φ k (ray b i a s)

def amplitudeSource (b : ℝ) (φ : ℝ → State) (i : Family) (a s : ℝ) : ℝ :=
  ∑ j, ∑ k with j < k, pair i (background b) j k * overlap b φ i j k a s

def spacingSource (b : ℝ) (φ : ℝ → State) (i : Family) (a s : ℝ) : ℝ :=
  ∑ j, speedDerivative i (background b) j * wave b φ j (ray b i a s)

def initialShift (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) : ℝ :=
  fderiv ℝ (magnetosonicRow i) (background b) (φ a) (deriv φ a)

def V₂ (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) : ℝ :=
  initialShift b φ i a +
    ∑ j, ∑ k with j < k, pair i (background b) j k *
      ∫ s in Ioi (0:ℝ), overlap b φ i j k a s

def B (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) : ℝ :=
  -∑ j ∈ Finset.univ.erase i, speedDerivative i (background b) j /
    (c b i - c b j) * projection b φ j a

def Q (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) : ℝ :=
  genuine i (background b) * V₂ b φ i a +
    fderiv ℝ (genuine i) (background b) (column i (background b)) *
      projection b φ i a * deriv (projection b φ i) a

variable {b D : ℝ} {φ : ℝ → State}

theorem overlap_eq (b : ℝ) (φ : ℝ → State) (i j k : Family) (a s : ℝ) :
    overlap b φ i j k a s = deriv (projection b φ j) (a+(c b i-c b j)*s) *
        deriv (projection b φ k) (a+(c b i-c b k)*s) := by
  rw [overlap,wave_ray,wave_ray]

theorem ray_continuous (b : ℝ) (i : Family) (a : ℝ) : Continuous (ray b i a) :=
  continuous_id.prodMk (continuous_const.add (continuous_const.mul continuous_id))

theorem overlap_continuous (h : PlaneProfile φ) (b : ℝ) (i j k : Family) (a : ℝ) :
    Continuous (overlap b φ i j k a) :=
  ((wave_smooth h b j).continuous.comp (ray_continuous b i a)).mul
    ((wave_smooth h b k).continuous.comp (ray_continuous b i a))

theorem overlap_integrable (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family)
    {j k : Family} (hjk : j ≠ k) (a : ℝ) :
    IntegrableOn (overlap b φ i j k a) (Ioi 0) := by
  obtain ⟨d,hd,hs⟩ := support_radius h
  have ht : IntegrableOn (overlap b φ i j k a) (Icc 0 (8*d/3)) :=
    (overlap_continuous h b i j k a).continuousOn.integrableOn_Icc
  refine (ht.union (integrableOn_zero (s := Ioi (8*d/3)) (μ := volume) (E := ℝ) |>.congr_fun
    (g := overlap b φ i j k a) ?_ measurableSet_Ioi)).mono_set ?_
  · intro s hs'
    exact (pair_zero hb hd.le hs hjk (z := ray b i a s) hs').symm
  · intro s hs'
    exact (le_or_gt s (8*d/3)).imp (fun e => ⟨le_of_lt hs',e⟩) id

theorem overlap_integral (hb : b ∈ fields) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) {j k : Family} (hjk : j ≠ k)
    (a : ℝ) {T : ℝ} (hT : 8*D/3 ≤ T) :
    (∫ s in (0:ℝ)..T, overlap b φ i j k a s) =
      ∫ s in Ioi (0:ℝ), overlap b φ i j k a s := by
  rw [intervalIntegral.integral_of_le (by linarith only [hD,hT] : 0 ≤ T)]
  symm
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  rintro s ⟨hs',hs''⟩
  exact pair_zero hb hD hs hjk (z := ray b i a s)
    (hT.trans_lt (lt_of_not_ge fun ht => hs'' ⟨hs',ht⟩))

theorem amplitude_integral (hb : b ∈ fields) (h : PlaneProfile φ) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) (a : ℝ) {T : ℝ} (hT : 8*D/3 ≤ T) :
    initialShift b φ i a + (∫ s in (0:ℝ)..T, amplitudeSource b φ i a s) = V₂ b φ i a := by
  have hc (j k : Family) : Continuous
      (fun s => pair i (background b) j k * overlap b φ i j k a s) :=
    continuous_const.mul (overlap_continuous h b i j k a)
  unfold V₂ amplitudeSource
  congr 1
  rw [intervalIntegral.integral_finset_sum
    (fun j _ => (continuous_finset_sum _ (fun k _ => hc j k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun k _ => (hc j k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul,
    overlap_integral hb hD hs i (Finset.mem_filter.mp hk).2.ne a hT]

theorem integrated_projection (hb : b ∈ fields) (h : PlaneProfile φ)
    {i j : Family} (hij : i ≠ j) (a T : ℝ) :
    (∫ s in (0:ℝ)..T, wave b φ j (ray b i a s)) =
      (projection b φ j (a+(c b i-c b j)*T) - projection b φ j a) / (c b i-c b j) := by
  have hd (s : ℝ) : HasDerivAt (fun r => projection b φ j (a+(c b i-c b j)*r))
      ((c b i-c b j) * wave b φ j (ray b i a s)) s := by
    have hc := (((projection_smooth h b j).differentiable (by simp)
      (a+(c b i-c b j)*s)).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul (c b i-c b j)).const_add a))
    rw [wave_ray,mul_comm (c b i-c b j) (deriv (projection b φ j) _)]
    simpa only [mul_one] using hc
  have hc := (wave_smooth h b j).continuous.comp (ray_continuous b i a)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun s _ => hd s) ((hc.intervalIntegrable _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul,mul_zero,add_zero] at he
  have hn : c b i ≠ c b j := (eigenvalue_injective (background_oblique hb)).ne hij
  rw [eq_div_iff (sub_ne_zero.mpr hn),mul_comm]
  exact he

theorem spacing_integral (hb : b ∈ fields) (h : PlaneProfile φ) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) (a : ℝ) {T : ℝ} (hT : 4*(|a|+D)/3 < T) :
    (∫ s in (0:ℝ)..T, spacingSource b φ i a s) =
      T * compression (background b) φ i a + B b φ i a := by
  have hc (j : Family) : Continuous
      (fun s => speedDerivative i (background b) j * wave b φ j (ray b i a s)) :=
    continuous_const.mul ((wave_smooth h b j).continuous.comp (ray_continuous b i a))
  unfold spacingSource B
  rw [intervalIntegral.integral_finset_sum (fun j _ => (hc j).intervalIntegrable _ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have he : (fun s => wave b φ i (ray b i a s)) = fun _ => deriv (projection b φ i) a := by
      ext s
      simp [wave_ray]
    rw [intervalIntegral.integral_const_mul,he,intervalIntegral.integral_const,sub_zero,
      smul_eq_mul]
    change _ = T * (speedDerivative i (background b) i * deriv (projection b φ i) a)
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := (Finset.mem_erase.mp hj).1.symm
    have hz := projection_zero hs b j (far_label hb hD hij hT)
    rw [label_ray] at hz
    rw [intervalIntegral.integral_const_mul,integrated_projection hb h hij,hz]
    ring

theorem B_zero (hs : ∀ x, D < |x| → φ x = 0)
    (b : ℝ) (i : Family) {a : ℝ} (ha : D < |a|) : B b φ i a = 0 := by
  simp [B,projection_zero hs b _ ha]

theorem V₂_zero (hb : b ∈ fields) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) {a : ℝ}
    (ha : (frame hb hD).radius 2 < |a|) : V₂ b φ i a = 0 := by
  have hv (j k : Family) (hjk : j ≠ k) (s : ℝ) (ht : 0 ≤ s) :
      overlap b φ i j k a s = 0 := by
    by_contra hn
    have hw := mul_ne_zero_iff.mp hn
    have hm := (frame hb hD).meeting i hjk (x := a+c b i*s) ht (m := 1) le_rfl
      (by rw [CoefficientSupport.Frame.radius_one]
          exact wave_support hs (i := j) (z := ray b i a s) hw.1)
      (by rw [CoefficientSupport.Frame.radius_one]
          exact wave_support hs (i := k) (z := ray b i a s) hw.2)
    change |a+c b i*s-c b i*s| ≤ (frame hb hD).radius 2 at hm
    rw [add_sub_cancel_right] at hm
    exact ha.not_le hm
  rw [V₂,initialShift,hs _ (((frame hb hD).D_le_radius 2).trans_lt ha),
    map_zero,ContinuousLinearMap.zero_apply,zero_add]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
  have he : EqOn (overlap b φ i j k a) (fun _ => 0) (Ioi (0:ℝ)) :=
    fun s ht => hv j k (Finset.mem_filter.mp hk).2.ne s (le_of_lt ht)
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  simp

theorem Q_zero (hb : b ∈ fields) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) {a : ℝ}
    (ha : (frame hb hD).radius 2 < |a|) : Q b φ i a = 0 := by
  simp [Q,V₂_zero hb hD hs i ha,
    projection_zero hs b i ((frame hb hD).D_le_radius 2 |>.trans_lt ha)]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.overlap_integrable
#print axioms MHDFourCusp.MHD.General.amplitude_integral
#print axioms MHDFourCusp.MHD.General.spacing_integral
#print axioms MHDFourCusp.MHD.General.V₂_zero
