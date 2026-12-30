import MHDFourCusp.GeneralTaylorState

/-!
# Uniform first-order expansion of the physical coefficient and its jet

The small error in the state jet is propagated through the true
coefficient before multiplying by the characteristic amplitude. We
estimate the physical differential uniformly on the magnetic tube.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Triple (constant linear)
open scoped ContDiff

variable {K : Set State} {u : State} {w z : Triple State} {f : State → ℝ}
    {D B M ε : ℝ}

theorem scaled_remainder (hv : Convex ℝ K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ f y)
    (hD : 0 ≤ D) (hd : ∀ y ∈ K, ‖fderiv ℝ f y‖ ≤ D)
    (hh : ∀ y ∈ K, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ D)
    (hl : ∀ y ∈ K, ∀ x ∈ K, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ D * ‖y-x‖)
    (hu : u ∈ K) (hw : w.1 ∈ K) (hB : 0 ≤ B)
    (he : 0 < ε) (hs : ε ≤ 1) (hz : ‖z‖ ≤ M)
    (hr : ‖w-constant u-ε • z‖ ≤ B*ε^2) :
    ‖Triple.map f w - constant (f u) - ε • linear (fderiv ℝ f u) z‖ ≤
      (2*D*(M+B)^2 + D*B)*ε^2 := by
  have h₁ : ‖w-constant u‖ ≤ (M+B)*ε := by
    refine (norm_le_norm_add_norm_sub' _ (ε • z)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg he.le]
    have hε : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right he.le hs
    exact (add_le_add (mul_le_mul_of_nonneg_left hz he.le)
      (hr.trans (mul_le_mul_of_nonneg_left hε hB))).trans_eq (by ring)
  have ht := Triple.remainder hv hf hD hh hl hu hw h₁
  have h₂ := (Triple.linear_bound (fderiv ℝ f u) (w - constant u - ε • z)).trans
    (mul_le_mul (hd u hu) hr (norm_nonneg _) hD)
  rw [Triple.linear_diff] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (linear (fderiv ℝ f u) (w - constant u)) _).trans
    ((add_le_add ht h₂).trans_eq (by ring))

theorem jet_taylor (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hf : ∀ y ∈ oblique, ContDiffAt ℝ ∞ f y) (M : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ C : ℝ in atTop, ∀ u ∈ K, ∀ w : Triple State, w.1 ∈ K →
      ∀ z : Triple State, ‖z‖ ≤ M → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖w-constant u-ε • z‖ ≤ B*ε^2 →
      ‖Triple.map f w - constant (f u) - ε • linear (fderiv ℝ f u) z‖ ≤ C*ε^2 := by
  obtain ⟨D,hD,hd,_,hh,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((smooth_cost hk hv ho hf).and (smooth_cost hk hv ho (f := fderiv ℝ f)
      (fun y hy => (hf y hy).fderiv_right (m := ∞) (by simp))))).exists
  filter_upwards [eventually_ge_atTop (2*D*(M+B)^2 + D*B)] with C hC
  intro u hu w hw z hz ε he hs hr
  exact (scaled_remainder hv (fun y hy => (hf y (ho hy)).differentiableAt (by simp))
    hD hd.2.1 hh hl hu hw hB he hs hz hr).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.jet_taylor
