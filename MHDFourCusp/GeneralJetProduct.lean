import MHDFourCusp.GeneralTaylorVariables

/-!
# Multiplication of scalar label jets with a cubic error

The two copies of the cross term in the second label derivative
are retained. The rate product is expanded before taking norms.
-/

set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace MHDFourCusp.MHD.General.Triple
open Filter Topology Set
open scoped ContDiff

def product (w z : Triple ℝ) : Triple ℝ :=
  (w.1*z.1,w.2.1*z.1+w.1*z.2.1,
    (w.2.2*z.1+w.2.1*z.2.1)+(w.2.1*z.2.1+w.1*z.2.2))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x v : X}

theorem dir_mul (v : X) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir v (fun y => f y * g y) x = dir v f x * g x + f x * dir v g x := by
  rw [dir,(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,dir]
  ring

theorem lift_product (v : X) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    lift v (fun y => f y * g y) x = product (lift v f x) (lift v g x) := by
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  have hd := (dir_smooth v hf).differentiableAt (by simp)
  have he := (dir_smooth v hg).differentiableAt (by simp)
  have hh : dir v (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => dir v f y * g y + f y * dir v g y := by
    filter_upwards [(hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y h₁ h₂
    exact dir_mul v (h₁.differentiableAt le_rfl) (h₂.differentiableAt le_rfl)
  refine Prod.ext rfl (Prod.ext hh.eq_of_nhds ?_)
  simp only [lift]
  rw [(dir_congr v hh).eq_of_nhds,dir,fderiv_add (hd.mul hg') (hf'.mul he),
    ContinuousLinearMap.add_apply]
  exact congrArg₂ (·+·) (dir_mul v hd hg') (dir_mul v hf' he)

variable {w z u b d : Triple ℝ} {A B R M ε : ℝ}

theorem product_le (hw : ‖w‖ ≤ A) (hz : ‖z‖ ≤ B) : ‖product w z‖ ≤ 4*A*B := by
  have hA := (norm_nonneg _).trans hw
  have hB := (norm_nonneg _).trans hz
  have h0 := mul_nonneg hA hB
  obtain ⟨w₀,w₁,w₂⟩ := scalar_le.mp hw
  obtain ⟨z₀,z₁,z₂⟩ := scalar_le.mp hz
  have term {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hA
  have pair {x y : ℝ} (hx : |x| ≤ A*B) (hy : |y| ≤ A*B) : |x+y| ≤ 2*A*B :=
    (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  exact scalar_le.mpr ⟨(term w₀ z₀).trans (by linarith only [h0]),
    (pair (term w₁ z₀) (term w₀ z₁)).trans (by linarith only [h0]),
    (abs_add_le _ _).trans ((add_le_add (pair (term w₂ z₀) (term w₁ z₁))
      (pair (term w₁ z₁) (term w₀ z₂))).trans_eq (by ring))⟩

theorem product_expansion (he : 0 < ε) (hs : ε ≤ 1)
    (hu : ‖u‖ ≤ M) (hb : ‖b‖ ≤ M) (hd : ‖d‖ ≤ M)
    (hw : ‖w‖ ≤ M*ε)
    (hz : ‖z-u-ε • b‖ ≤ A*ε^2)
    {v : Triple ℝ} (hv : ‖w-ε • v-ε^2 • d‖ ≤ B*ε^3) :
    ‖product z w - ε • product u v - ε^2 • (product u d + product b v)‖ ≤
      (4*A*M + 4*M*B + 4*M*(M+B))*ε^3 := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv) (pow_pos he _)
  have h₁ : ‖w-ε • v‖ ≤ (M+B)*ε^2 := by
    refine (norm_le_norm_add_norm_sub' _ (ε^2 • d)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    have hε := pow_le_pow_of_le_one he.le hs (by decide : 2 ≤ 3)
    exact (add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
      (hv.trans (mul_le_mul_of_nonneg_left hε hB))).trans_eq (by ring)
  have h₂ : ‖ε • (w-ε • v)‖ ≤ ε*((M+B)*ε^2) := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left h₁ he.le
  have aux := product_le hz hw
  have aux' := product_le hu hv
  have aux'' := product_le hb h₂
  have eq : product z w - ε • product u v - ε^2 • (product u d + product b v) =
      product (z-u-ε • b) w + product u (w-ε • v-ε^2 • d) +
      product b (ε • (w-ε • v)) := by
    ext <;> simp [product] <;> ring
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add aux aux')) aux'').trans_eq (by ring))

end MHDFourCusp.MHD.General.Triple
end

#print axioms MHDFourCusp.MHD.General.Triple.product_expansion
