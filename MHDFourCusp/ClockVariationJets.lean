import MHDFourCusp.ClockVariationLaw

/-!
# First and second spatial derivatives in a common weight

The two first jets are compared before taking any quotient by J.
Differentiating the normalized pressure column on the reference label
gives an identity for the only second derivatives needed separately.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open MHD MHD.Divergence Filter Topology
open scoped ContDiff

variable {ε J Y L b m : ℝ} {U V : Field} {z : Point} {a w : Jet}

theorem dist_le (hm : 0 ≤ m) (h₁ : ∀ k, |w.1 k - a.1 k| ≤ m)
    (h₂ : ∀ j k, |w.2 j k - a.2 j k| ≤ m) : dist w a ≤ m := by
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm]
  refine ⟨(pi_norm_le_iff_of_nonneg hm).mpr fun k => ?_,
    (pi_norm_le_iff_of_nonneg hm).mpr fun j => (pi_norm_le_iff_of_nonneg hm).mpr fun k => ?_⟩
  · rw [Pi.sub_apply,Real.norm_eq_abs]
    exact h₁ k
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs]
  exact h₂ j k

theorem near (he : 0 < ε) (hL : 0 < L)
    (h₁ : ∀ k, |U z k - a.1 k| ≤ L*ε)
    (h₂ : ∀ j k, |J * grad U z j k - ε * a.2 j k| ≤ L*ε^2) :
    dist (jet ε J U z) a ≤ L*ε := by
  refine dist_le (mul_pos hL he).le h₁ fun j k => ?_
  apply le_of_mul_le_mul_left _ he
  calc
    _ = |J * grad U z j k - ε * a.2 j k| := by
      conv_lhs => lhs; rw [← abs_of_pos he]
      rw [← abs_mul]
      simp only [jet]
      field_simp
    _ ≤ _ := (h₂ j k).trans_eq (by ring)

theorem mixed_column (h : ContDiffAt ℝ 2 U z) (j : Fin 3) (k : Slot) :
    mixed U z j k = fderiv ℝ (fun a => fderiv ℝ U a (dx j)) z (dx 0) k := by
  have hd : DifferentiableAt ℝ (fun a => fderiv ℝ U a (dx j)) z :=
    ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const (dx j))
  have hg : D (dx j) (field U k) =ᶠ[𝓝 z] field (fun a => fderiv ℝ U a (dx j)) k := by
    filter_upwards [h.eventually (by simp)] with a ha
    exact D_field (ha.differentiableAt (by decide)) k _
  rw [mixed,D,hg.fderiv_eq]
  exact D_field hd k _

theorem mixed_sub (hu : ContDiffAt ℝ 2 U z) (hv : ContDiffAt ℝ 2 V z)
    (j : Fin 3) (k : Slot) :
    mixed U z j k - mixed V z j k = mixed (U-V) z j k := by
  have hg : D (dx j) (field (U-V) k) =ᶠ[𝓝 z] fun a =>
      D (dx j) (field U k) a - D (dx j) (field V k) a := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with a h₁ h₂
    exact D_sub (field_diff (h₁.differentiableAt (by decide)) k)
      (field_diff (h₂.differentiableAt (by decide)) k) _
  unfold mixed
  rw [← D_sub (D_diff (field_smooth hu k) (dx j)) (D_diff (field_smooth hv k) (dx j)),
    D,D,hg.fderiv_eq]

theorem jet_difference (he : 0 < ε) (hj : 0 < J)
    (h₁ : ∀ k, |U z k - V z k| ≤ ε^28)
    (h₂ : ∀ j k, |grad U z j k - grad V z j k| ≤ ε^28) :
    dist (jet ε J U z) (jet ε J V z) ≤ ε^28 + J * ε^27 := by
  refine dist_le (by positivity) (fun k => (h₁ k).trans (le_add_of_nonneg_right
    (by positivity))) (fun j k => ?_)
  simp only [jet,← mul_sub,abs_mul,abs_of_pos (div_pos hj he)]
  refine le_add_of_nonneg_of_le (by positivity)
    ((mul_le_mul_of_nonneg_left (h₂ j k) (div_pos hj he).le).trans_eq ?_)
  field_simp
  ring

theorem tensor_difference (he : 0 < ε)
    (hq : ∀ j k, |mixed U z j k - mixed V z j k| ≤ ε^28) (j : Fin 3) (k : Slot) :
    |tensor ε J U z j k - tensor ε J V z j k| ≤ J^2 * ε^27 := by
  rw [tensor,tensor,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg J) he.le)]
  refine (mul_le_mul_of_nonneg_left (hq j k) (div_nonneg (sq_nonneg J) he.le)).trans_eq ?_
  field_simp
  ring

theorem pressure_hessian {path : ℝ → Point} {G : ℝ → ℝ}
    (h : ContDiffAt ℝ 2 U (path b)) (hj : 0 < G b)
    (hc : HasDerivAt path (G b • dx 0) b) (ht : HasDerivAt G Y b) (j : Fin 3)
    (hg : ∀ᶠ d in 𝓝 b, G d * grad U (path d) j p = G b * grad U (path b) j p) :
    G b * |tensor ε (G b) U (path b) j p| = |Y| * |(jet ε (G b) U (path b)).2 j p| := by
  have hd := (D_diff (field_smooth h p) (dx j)).hasFDerivAt.comp_hasDerivAt b hc
  have he := (ht.mul hd).unique
    ((hasDerivAt_const b (G b * grad U (path b) j p)).congr_of_eventuallyEq hg)
  rw [map_smul,smul_eq_mul] at he
  change Y * grad U (path b) j p + G b * (G b * mixed U (path b) j p) = 0 at he
  have eq : G b * tensor ε (G b) U (path b) j p =
      -Y * (jet ε (G b) U (path b)).2 j p := by
    simp only [tensor,jet,div_eq_mul_inv]
    linear_combination G b * ε⁻¹ * he
  simpa only [abs_mul,abs_neg,abs_of_pos hj] using congrArg abs eq

end MHDFourCusp.Terminal.ClockVariation
end
