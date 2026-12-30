import MHDFourCusp.GraphDomain
import MHDFourCusp.DifferenceCurrent

/-!
# Full eight-component spacelike inequality on a fixed state ball

The derivative acts on the vector of *all three* quadratic fluxes at
once. The domain norm of the derivative is the sup norm. This avoids
a factor of three, which would lose the strict margin.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cartesian FullAtlas Set Filter Topology MHD
open MHD.Divergence (dx)
open scoped ContDiff

theorem top_regular {R : Height} {n : ℕ}
    (h : ContDiff ℝ n (fun z : ℝ × Y 2 => R z.1 z.2)) : ContDiff ℝ n (top R) := by
  have hy : ContDiff ℝ n (transverse : Space 2 → Y 2) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (some i.succ)
  exact h.comp ((longitudinal 2).contDiff.prodMk hy)

theorem Admissible.norm_deriv {R : Height} (h : Admissible R) (p : Space 2) :
    ‖fderiv ℝ (top R) p‖ ≤ 9/16 := by
  have lip : LipschitzWith (9/16) (top R) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq]
    norm_num
    exact abs_sub_le_iff.mpr ⟨h.slope x y,(dist_comm y x) ▸ h.slope y x⟩
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := p) lip

theorem Admissible.flux {R : Height} (h : Admissible R) (p : Space 2)
    (w : Fin 3 → ℝ) {D : ℝ} (hD : 0 ≤ D) (bound : ∀ j, |w j| ≤ D) :
    |∑ j, fderiv ℝ (top R) p (dx j)*w j| ≤ 9/16*D := by
  let W : Space 2 := ∑ j, w j • dx j
  have price : ‖W‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro j
    cases j with
    | none => simpa [W,dx,e,Finset.sum_apply,Pi.single_apply] using hD
    | some j =>
      simpa [W,dx,e,Finset.sum_apply,Pi.single_apply,eq_comm,Real.norm_eq_abs] using bound j
  have est := ((fderiv ℝ (top R) p).le_opNorm W).trans
    (mul_le_mul (h.norm_deriv p) price (norm_nonneg _) (by norm_num))
  simpa only [W,map_sum,map_smul,smul_eq_mul,Real.norm_eq_abs,mul_comm] using est

/-- In the graph coordinates this is A₀ − ∑ RⱼAⱼ ≥ I/128, with a
single radius valid for every admissible differentiable roof. -/
theorem spacelike_ball :
    ∃ r > (0:ℝ), Metric.closedBall rest r ⊆ oblique ∧
      ∀ (R : Height), Admissible R → ∀ (p : Space 2) (u : State),
        u ∈ Metric.closedBall rest r → ∀ z : State,
        1/128*‖z‖^2 ≤ metric u z z -
          ∑ j : Fin 3, fderiv ℝ (top R) p (dx j) * metric u (symbol j u z) z := by
  obtain ⟨d,hd,ho,hs⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  have hw : ∀ᶠ u in 𝓝 rest, ∀ l, 1/2 < weight u l := by
    apply eventually_all.mpr
    intro l
    apply continuousAt_const.eventually_lt (MHD.weight_smooth rest_oblique.1 l).continuousAt
    rw [CartesianEnergy.weight_rest]
    norm_num
  obtain ⟨s,hsp,w⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hw
  have sub := Metric.closedBall_subset_closedBall (x := rest) (min_le_left d s)
  refine ⟨min d s,lt_min hd hsp,sub.trans ho,?_⟩
  intro R h p u hu z
  have lo := CartesianEnergy.metric_lower (u := u)
    (fun l => (w (Metric.closedBall_subset_closedBall (min_le_right d s) hu) l).le) z
  have ok := (ho (sub hu)).1
  have hp := ConeSpeed.metric_nonneg ok z
  have price := h.flux p (fun j => metric u (symbol j u z) z)
    (show 0 ≤ 7/4*metric u z z by positivity)
    (fun j => (ConeSpeed.symbol_bound j ok z).trans
      (mul_le_mul_of_nonneg_right (hs _ (sub hu) j).le hp))
  linarith only [lo,(le_abs_self _).trans price]

end MHDFourCusp.Cauchy
end
#print axioms MHDFourCusp.Cauchy.top_regular
#print axioms MHDFourCusp.Cauchy.spacelike_ball
