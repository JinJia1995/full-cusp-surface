import MHDFourCusp.TiltedRestart27Limit
import MHDFourCusp.CubeTrace

/-!
# Interchanging varying final times and weak-data approximations

The quantitative estimate in the physical variables avoids assuming
a modulus of convergence in the index. Only the already fixed common
ultrafilter is used. The same argument handles the sign change of
the real cubic root at the moving contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem tendsto_of_cube {ι : Type*} {l : Filter ι} {f : ι → E} {v : E} {g : ι → ℝ}
    (bound : ∀ᶠ i in l, ‖f i-v‖^3 ≤ g i) (zero : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  filter_upwards [bound,zero.eventually (gt_mem_nhds (pow_pos hδ 3))] with i hi small
  rw [dist_eq_norm]
  exact lt_of_not_ge fun hn => not_le_of_gt (hi.trans_lt small) (pow_le_pow_left₀ hδ.le hn 3)

private theorem cubic_absolute (a b : ℝ) : |a-b|^3 ≤ 4*|a^3-b^3| := by
  have step (a b : ℝ) (h : b ≤ a) : |a-b|^3 ≤ 4*|a^3-b^3| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a+b)),le_abs_self (a^3-b^3)]
  rcases le_total b a with le|le
  · exact step a b le
  rw [abs_sub_comm a,abs_sub_comm (a^3)]
  exact step b a le

theorem root_continuous : Continuous signedRealCubeRoot := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  apply tendsto_of_cube (g := fun y => 4*|y-x|)
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    simpa only [CubeTrace.cube] using cubic_absolute (signedRealCubeRoot y) (signedRealCubeRoot x)
  have c : Continuous (fun y : ℝ => 4*|y-x|) := by fun_prop
  simpa using c.tendsto x

omit [NormedSpace ℝ E] in
theorem endpoint_price {t₀ T s K : ℝ} {f : ℝ → E} {v : E}
    (hs : s ∈ Ico t₀ T)
    (bound : ∀ t ∈ Ico t₀ T, ‖f s-f t‖^3 ≤ K*|s-t|)
    (lim : Tendsto f (𝓝[<] T) (𝓝 v)) :
    ‖f s-v‖^3 ≤ K*|s-T| := by
  have ht : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := f s)).sub lim).norm.pow 3)
    ((ht.const_sub s).abs.const_mul K)
    (eventually_of_mem (Ico_mem_nhdsLT (hs.1.trans_lt hs.2)) bound)

omit [NormedSpace ℝ E] in
theorem interchange [ProperSpace E] {t₀ T K : ℝ} {G : ℕ → ℝ} {f : ℕ → ℝ → E}
    {v : ℕ → E} {u : ℝ → E} (start : t₀ < T) (times : Tendsto G along (𝓝 T))
    (price : ∀ᶠ i in along, ∀ t ∈ Ico t₀ (G i), ‖f i t-v i‖^3 ≤ K*|t-G i|)
    (lim : ∀ t ∈ Ioo t₀ T, Tendsto (fun i => f i t) along (𝓝 (u t))) :
    Tendsto v along (𝓝 (limUnder (𝓝[<] T) u)) ∧
    Tendsto u (𝓝[<] T) (𝓝 (limUnder (𝓝[<] T) u)) ∧
    ∀ t ∈ Ioo t₀ T, ‖u t-limUnder (𝓝[<] T) u‖^3 ≤ K*|t-T| := by
  have late (t) (ht : t ∈ Ioo t₀ T) :
      ∀ᶠ i in along, ‖f i t-v i‖^3 ≤ K*|t-G i| := by
    filter_upwards [price,times.eventually (lt_mem_nhds ht.2)] with i hi big
    exact hi t ⟨ht.1.le,big⟩
  obtain ⟨s,lo,hi⟩ := exists_between start
  have hs : s ∈ Ioo t₀ T := ⟨lo,hi⟩
  let B := max 1 (K*|s-T|+1) + (‖u s‖+1)
  have bounded : ∀ᶠ i in along, v i ∈ Metric.closedBall (0:E) B := by
    filter_upwards [late s hs,((times.const_sub s).abs.const_mul K).eventually
      (gt_mem_nhds (lt_add_one _)),(lim s hs).norm.eventually (gt_mem_nhds (lt_add_one _))]
      with i hcost top norm
    have norm' : ‖f i s - v i‖ ≤ max 1 (K*|s-T|+1) := by
      rcases le_total ‖f i s - v i‖ 1 with h|h
      · exact h.trans (le_max_left _ _)
      have pow := pow_le_pow_right₀ h (by decide : 1 ≤ 3)
      rw [pow_one] at pow
      exact (pow.trans (hcost.trans top.le)).trans (le_max_right _ _)
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [norm_sub_rev] at norm'
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le (v i) (f i s))).trans (add_le_add norm' norm.le)
  have hv := (chosen (fun i (_ : ℝ) => v i) 0 (isCompact_closedBall (0:E) B) bounded).2
  let V := limUnder along v
  change Tendsto v along (𝓝 V) at hv
  have result (t) (ht : t ∈ Ioo t₀ T) : ‖u t-V‖^3 ≤ K*|t-T| :=
    le_of_tendsto_of_tendsto (((lim t ht).sub hv).norm.pow 3)
      ((times.const_sub t).abs.const_mul K) (late t ht)
  have hu : Tendsto u (𝓝[<] T) (𝓝 V) := by
    apply tendsto_of_cube (eventually_of_mem (Ioo_mem_nhdsLT start) result)
    have h : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa only [sub_self,abs_zero,mul_zero] using (h.sub_const T).abs.const_mul K
  rw [hu.limUnder_eq]
  exact ⟨hv,hu,result⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.interchange
