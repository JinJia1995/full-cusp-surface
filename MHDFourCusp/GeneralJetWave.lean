import MHDFourCusp.GeneralJetLinear
import MHDFourCusp.GeneralSource
import MHDFourCusp.GeneralTranslation

/-!
# Exact comparison formula for waves along a moving family

Both label derivatives are evaluated at the same physical point as
the nonlinear wave. In particular the second derivative contains
the derivative of the spacing in addition to the square of the
spacing. Neither term requires division by a spacing.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point Scalar Field)
open Interaction (spacing graph)
open Wall (mhd spatial)
open scoped ContDiff

variable {x g : Scalar} {q : Point}

theorem graph_diff (hx : DifferentiableAt ℝ x q) (hg : DifferentiableAt ℝ g (graph x q)) :
    dir (0,1) (g ∘ graph x) q = spacing x q * dir (0,1) g (graph x q) := by
  rw [dir,(hg.hasFDerivAt.comp q (Interaction.graph_hasFDerivAt hx)).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  change fderiv ℝ g (graph x q) (0,spacing x q) = _
  rw [show ((0,spacing x q) : Point) = spacing x q • ((0,1):Point) by ext <;> simp,
    map_smul,smul_eq_mul]
  rfl

def graphTriple (J A : ℝ) (w : Triple ℝ) : Triple ℝ :=
  (w.1,J*w.2.1,A*w.2.1+J^2*w.2.2)

theorem graph_lift (hx : ContDiffAt ℝ ∞ x q) (hg : ContDiffAt ℝ ∞ g (graph x q)) :
    lift (0,1) (g ∘ graph x) q =
      graphTriple (spacing x q) (dir (0,1) (spacing x) q) (lift (0,1) g (graph x q)) := by
  have h₁ := (Interaction.graph_hasFDerivAt (hx.differentiableAt (by simp))).differentiableAt
  have near {f : Scalar} {y : Point} (h : ContDiffAt ℝ ∞ f y) :
      ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w :=
    ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hw => hw.differentiableAt le_rfl
  have he : dir (0,1) (g ∘ graph x) =ᶠ[𝓝 q]
      fun y => spacing x y * dir (0,1) g (graph x y) := by
    filter_upwards [near hx,
      h₁.continuousAt.eventually (near hg)] with y hy hy'
    exact graph_diff hy hy'
  have hJ : DifferentiableAt ℝ (spacing x) q :=
    (dir_smooth (0,1) hx).differentiableAt (by simp)
  have hw := (dir_smooth (0,1) hg).differentiableAt (by simp)
  have hd := hJ.hasFDerivAt.mul (hw.comp q h₁).hasFDerivAt
  refine Prod.ext rfl (Prod.ext he.eq_of_nhds ?_)
  simp only [lift]
  rw [(dir_congr (0,1) he).eq_of_nhds]
  change dir (0,1) (fun y => spacing x y * (dir (0,1) g ∘ graph x) y) q =
    dir (0,1) (spacing x) q * dir (0,1) g (graph x q) +
      spacing x q ^ 2 * dir (0,1) (dir (0,1) g) (graph x q)
  rw [dir,hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h₂ := graph_diff (hx.differentiableAt (by simp)) hw
  unfold dir at *
  rw [h₂,Function.comp_apply]
  ring

theorem wave_lift {U : Field} {ε : ℝ} (j : Family) (hx : ContDiffAt ℝ ∞ x q)
    (hw : ContDiffAt ℝ ∞ (PlaneEquations.wave U j) (graph x q)) :
    lift (0,1) (fun y => PlaneEquations.wave U j (graph x y) / ε) q =
      ε⁻¹ • graphTriple (spacing x q) (dir (0,1) (spacing x) q)
        (spatial mhd j 0 U (graph x q),spatial mhd j 1 U (graph x q),spatial mhd j 2 U (graph x q)) := by
  have hg : ContDiffAt ℝ ∞ (graph x) q := contDiffAt_fst.prodMk hx
  have he : (fun y => PlaneEquations.wave U j (graph x y) / ε) =
      (fun y => ε⁻¹ • (PlaneEquations.wave U j ∘ graph x) y) := by
    funext y
    rw [div_eq_mul_inv,mul_comm,smul_eq_mul,Function.comp_apply]
  rw [he,lift_smul _ _ (hw.comp q hg),graph_lift hx hw]
  rfl

theorem free_lift {φ : ℝ → State} (hf : PlaneProfile φ) (b : ℝ) (i j : Family) (t a : ℝ) :
    lift (0,1) (fun y : Point => wave b φ j (ray b i y.2 y.1)) (t,a) =
      let w := deriv (projection b φ j)
      let y := a+(c b i-c b j)*t
      (iteratedDeriv 0 w y,iteratedDeriv 1 w y,iteratedDeriv 2 w y) := by
  have hm : ContDiffAt ℝ ∞ (fun y : Point => wave b φ j (ray b i y.2 y.1)) (t,a) :=
    (wave_smooth hf b j).contDiffAt.comp _ (contDiffAt_fst.prodMk
      (contDiffAt_snd.add (contDiffAt_const.mul contDiffAt_fst)))
  rw [lift_trace hm]
  simp only [Triple.trace,wave_ray,iteratedDeriv_succ,iteratedDeriv_zero]
  simp_rw [show deriv (fun y => deriv (projection b φ j) (y+(c b i-c b j)*t)) =
    fun y => deriv (deriv (projection b φ j)) (y+(c b i-c b j)*t) from
    funext (deriv_comp_add_const _ _),deriv_comp_add_const]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.wave_lift
#print axioms MHDFourCusp.MHD.General.free_lift
