import MHDFourCusp.TiltedFullResidualFactor
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Chart)

theorem differentiated_spacing_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F U : ℝ → E} {J : ℝ → ℝ} {s dJ : ℝ} {dF dU : E}
    (hF : HasDerivAt F dF s) (hU : HasDerivAt U dU s)
    (hJ : HasDerivAt J dJ s) (hf : F = fun t => J t • U t) :
    dF = dJ • U s + J s • dU := by
  rw [hf] at hF
  have hh := hF.unique (hJ.smul hU)
  simpa only [add_comm] using hh

set_option maxHeartbeats 500000 in
theorem residual_fine_fullChange (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (ξ : Grad Q) {s dl dJ : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hn : ξ normalIndex = 0) (hx : ∀ k, (ξ k).2.1 = 0)
    (hZ : HasDerivAt Z w s) (hr : (symbols e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s)
    (hJ : HasDerivAt (fun t => (Z t).2.1.1) dJ s) :
    let A := operator e (Z s)
    let D := fderiv ℝ (operator e) (Z s) w
    let U := unitOp e (Z s)
    let V := fderiv ℝ (unitOp e) (Z s) w
    fine (fullChange A D (g s)⁻¹ dl (a s) b ξ) =
      dJ • fine (fullValue U (g s)⁻¹ (a s) ξ) +
      (Z s).2.1.1 • fine (fullChange U V (g s)⁻¹ dl (a s) b ξ) := by
  dsimp only
  let L : ℝ → ℝ := fun t => (g t)⁻¹
  let O : ℝ → (Grad Q →L[ℝ] Rows) := fun t => operator e (Z t)
  let U : ℝ → (Grad Q →L[ℝ] Rows) := fun t => unitOp e (Z t)
  let D : Grad Q →L[ℝ] Rows := fderiv ℝ (operator e) (Z s) w
  let V : Grad Q →L[ℝ] Rows := fderiv ℝ (unitOp e) (Z s) w
  have hO : HasDerivAt O D s :=
    ((op_smooth hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hZ
  have hU : HasDerivAt U V s :=
    ((unitOp_smooth hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hZ
  have h₁ : HasDerivAt (fun t => fine (fullValue (O t) (L t) (a t) ξ))
      (fine (fullChange (O s) D (L s) dl (a s) b ξ)) s :=
    fine.hasFDerivAt.comp_hasDerivAt s (fullValue_line ξ (show HasDerivAt L dl s from hg) ha hO)
  have h₂ : HasDerivAt (fun t => fine (fullValue (U t) (L t) (a t) ξ))
      (fine (fullChange (U s) V (L s) dl (a s) b ξ)) s :=
    fine.hasFDerivAt.comp_hasDerivAt s (fullValue_line ξ (show HasDerivAt L dl s from hg) ha hU)
  exact differentiated_spacing_factor h₁ h₂ hJ (funext fun t =>
    residual_fine_fullValue e (Z t) (g t) (a t) ξ hn hx)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
