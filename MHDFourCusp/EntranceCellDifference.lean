import MHDFourCusp.EntranceCellCalculus

/-!
# Comparing a smooth function at two weighted jets

The difference of its directional derivatives splits into a change
of its differential and a change of the tangent vector. Local
Lipschitz estimates suffice for both terms. The weight is fixed at
each sample point and need not be bounded.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp MHD Set Filter Topology
open MHD.PressureRows (HasD D)
open scoped ContDiff

variable {I X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter I} {x : I → X} {a : X} {f g : I → X → E} {v w : I → E} {r : I → ℝ}

theorem scaled_derivative {p : X} {f : X → E} (h : DifferentiableAt ℝ f p) (c : ℝ) (a : X) :
    HasD p a (fun z => c • f z) (c • D a f p) :=
  ((HasD.const p a c).smul (HasD.eval h a)).change (by rw [zero_smul,zero_add])

theorem Uniform.map_difference {u : E} (h : Uniform l (fun i => r i • (v i - w i)))
    (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    {A : E → F} (ha : ContDiffAt ℝ ∞ A u) :
    Uniform l (fun i => r i • (A (v i) - A (w i))) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨K,S,hS,hl⟩ := (ha.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  apply Uniform.of_le (C := K*C)
  filter_upwards [hb,hv.eventually (eventually_mem_set.mpr hS),
    hw.eventually (eventually_mem_set.mpr hS)] with i hi hi₁ hi₂
  rw [norm_smul,← dist_eq_norm] at hi ⊢
  exact (mul_le_mul_of_nonneg_left (hl.dist_le_mul _ hi₁ _ hi₂) (norm_nonneg (r i))).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hi K.coe_nonneg)

theorem Uniform.vanish (h : Uniform l v) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => r i • v i) l (𝓝 0) := by
  obtain ⟨C,hC,hv⟩ := h
  refine squeeze_zero_norm' (a := fun i => ‖r i‖ * C) ?_ ?_
  · filter_upwards [hv] with i hi
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  simpa using hr.norm.mul_const C

theorem Along.map_difference {u : E}
    (h : Along l x a (fun i p => r i • (f i p - g i p)))
    (hd : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (x i)) (hg : Along l x a g)
    (hv : Tendsto (fun i => f i (x i)) l (𝓝 u))
    (hw : Tendsto (fun i => g i (x i)) l (𝓝 u))
    {A : E → F} (ha : ContDiffAt ℝ ∞ A u) :
    Along l x a (fun i p => r i • (A (f i p) - A (g i p))) := by
  have hc : ∀ᶠ i in l, DifferentiableAt ℝ A (f i (x i)) ∧ DifferentiableAt ℝ A (g i (x i)) := by
    have hh := (ha.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    exact ((hv.eventually hh).and (hw.eventually hh)).mono fun _ hi =>
      ⟨hi.1.differentiableAt le_rfl,hi.2.differentiableAt le_rfl⟩
  have hz : Uniform l (fun i => r i • (D a (f i) (x i) - D a (g i) (x i))) := by
    apply h.der.congr
    filter_upwards [hd,hg.diff] with i hi hj
    exact (scaled_derivative (hi.sub hj) (r i) a).value.trans
      (congrArg (r i • ·) ((HasD.eval hi a).sub (HasD.eval hj a)).value)
  have hf := ha.fderiv_right (m := ∞) (by simp)
  have hh := (h.val.map_difference hv hw hf).apply hg.der
  have hl : Uniform l (fun i => fderiv ℝ A (f i (x i))) :=
    Uniform.tendsto (hf.continuousAt.tendsto.comp hv)
  refine Along.make ((hl.apply hz).add hh) ?_ (h.val.map_difference hv hw ha)
  filter_upwards [hd,hg.diff,hc] with i hi hj hk
  have hm := (HasD.eval hk.1 _).comp (HasD.eval hi a)
  have hn := (HasD.eval hk.2 _).comp (HasD.eval hj a)
  apply (scaled_derivative (hm.sub hn).diff (r i) a).change
  rw [(hm.sub hn).value]
  simp only [D,map_smul,map_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    smul_sub]
  abel

theorem Along.scale_down {e : I → ℝ} {n m : ℕ} (he : ∀ i, 0 < e i)
    (hu : ∀ i, e i ≤ 1) (hle : n ≤ m)
    (h : Along l x a (fun i p => ((e i)^m)⁻¹ • f i p)) :
    Along l x a (fun i p => ((e i)^n)⁻¹ • f i p) := by
  have hs : Uniform l (fun i => (e i)^(m-n)) :=
    Uniform.of_le (C := 1) (Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs,abs_of_pos (pow_pos (he i) _)]
      exact pow_le_one₀ (he i).le (hu i))
  apply ((Along.const hs).smul h).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun p => ?_
  dsimp only
  rw [smul_smul,pow_sub₀ _ (he i).ne' hle]
  congr 1
  field_simp [(he i).ne']
  rw [mul_comm]

end MHDFourCusp.Terminal.EntranceCell
end
