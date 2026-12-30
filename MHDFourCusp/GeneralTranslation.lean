import MHDFourCusp.GeneralDrift

/-!
# Leading physical jet on any moving ray

An order m derivative from family j can be evaluated along a family i
ray up to a quadratic error. The cost of moving its inverse label to
the frozen location uses only one more derivative of the initial
projection, with no bound on derivatives of the solution map in ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace MHDFourCusp.MHD.General.Window
open PlaneEquations (Point)
open Set
open PlaneFlow (Below)
open PlaneRays (Profile α event)
open Wall (mhd spatial)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C ε M L R G : ℝ} {N : ℕ} {z : Point}

theorem projection_lip (h : Window T K U b φ R N τ M C ε)
    (hf : PlaneProfile φ) (j : Family) {m : ℕ} (hm : m+1 ≤ N) (x y : ℝ) :
    |iteratedDeriv m (deriv (projection b φ j)) x -
      iteratedDeriv m (deriv (projection b φ j)) y| ≤ M * |x-y| := by
  have hs := (contDiff_infty_iff_deriv.mp (projection_smooth hf b j)).2
  have hd := (contDiff_infty.mp hs (m+1)).differentiable_iteratedDeriv m
    (by exact_mod_cast Nat.lt_succ_self m)
  have hb (t : ℝ) : ‖deriv (iteratedDeriv m (deriv (projection b φ j))) t‖ ≤ M := by
    rw [Real.norm_eq_abs,← iteratedDeriv_succ]
    exact (h.jets j _ hm t).1
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ => hd t)
    (fun t _ => hb t) (mem_univ y) (mem_univ x)

theorem translation (h : Window T K U b φ R N τ M C ε) (hf : PlaneProfile φ)
    (co : StrongEstimate.Coeff K G) (hbk : background b ∈ K)
    (hL : 0 ≤ L) (hl : ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ L * ‖u-v‖)
    (hz : Below T z) (ht : z.1 ≤ τ) (i j : Family) {t : ℝ} (hs : t ∈ Icc 0 z.1)
    {m : ℕ} (hm : m+1 ≤ N) :
    |spatial mhd j m U (event U i z t) -
      ε * iteratedDeriv m (deriv (projection b φ j)) (α U i z + (c b i - c b j)*t)| ≤
    (C*(2*M)^2*τ + M + M*(2*shiftCost G L M τ)) * ε^2 := by
  have he := h.pos
  have hy := h.bg.event_below i hz hs
  have hw := h.wave hy (hs.2.trans ht) j m (by omega)
  have ha := h.label_shift co hbk hL hl hz ht i j hs
  have hh := (h.projection_lip hf j hm _ _).trans (mul_le_mul_of_nonneg_left ha h.bound.le)
  refine (abs_sub_le _ _ _).trans ((add_le_add hw (d := ε * (M*(2*shiftCost G L M τ * ε))) ?_).trans_eq ?_)
  · rw [← mul_sub,abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left hh he.le
  · ring

end MHDFourCusp.MHD.General.Window
end

#print axioms MHDFourCusp.MHD.General.Window.translation
