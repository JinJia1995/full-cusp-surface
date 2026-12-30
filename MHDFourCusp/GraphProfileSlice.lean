import MHDFourCusp.GraphSlice
import MHDFourCusp.GraphSolve

/-!
# Uniform energy on a family of spacelike graphs

The auxiliary slot of the graph profile records the slope. Its derivative
of order k therefore uses the derivative of order k+1 of the height.
No estimate on the absolute height is needed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphSlice
open Cusp Cusp.StripNorm Cauchy.Native GraphRestart
open Set
open scoped ContDiff

variable {R : ℝ → ℝ} {u : ℝ → State}

/-- The exact derivative in the encoded slot, including order zero. -/
theorem profile_jet (hR : ContDiff ℝ ∞ R) (hu : ContDiff ℝ ∞ u) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (GraphRestart.profile R u) x =
      encode (iteratedDeriv k u x) (iteratedDeriv (k+1) R x) := by
  let A : ℝ →L[ℝ] State := (ContinuousLinearMap.id ℝ ℝ).smulRight axis
  have hs := (contDiff_infty_iff_deriv.mp hR).2
  have hh : GraphRestart.profile R u = (decode ∘ u) + (A ∘ deriv R) := rfl
  have h₁ := (contDiff_infty.mp (decode.contDiff.comp hu) k).contDiffAt (x := x)
  have h₂ := (contDiff_infty.mp (A.contDiff.comp hs) k).contDiffAt (x := x)
  rw [hh,iteratedDeriv_add h₁ h₂,iteratedDeriv_succ']
  simp only [iteratedDeriv_eq_iteratedFDeriv,
    decode.iteratedFDeriv_comp_left ((contDiff_infty.mp hu k).contDiffAt (x := x)) le_rfl,
    A.iteratedFDeriv_comp_left ((contDiff_infty.mp hs k).contDiffAt (x := x)) le_rfl]
  rfl

theorem profile_tail {D : ℝ} (hu : ∀ x, D ≤ |x| → u x = rest)
    (hR : ∀ x, D ≤ |x| → deriv R x = 0) (x : ℝ) (hx : D ≤ |x|) :
    GraphRestart.profile R u x = rest := by
  simp [GraphRestart.profile,encode,hu x hx,hR x hx,decode_eq]

theorem profile_bound {M L : ℝ} (hR : ContDiff ℝ ∞ R) (hu : ContDiff ℝ ∞ u)
    (hM : ∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k u x‖ ≤ M)
    (hL : ∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ L)
    (k : ℕ) (hk : k ≤ 6) (x : ℝ) :
    ‖iteratedDeriv k (GraphRestart.profile R u) x‖ ≤ ‖decode‖ * M + L * ‖axis‖ := by
  rw [profile_jet hR hu,encode]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (decode.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM k hk x) (norm_nonneg _))
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hL k hk x) (norm_nonneg _)

/-- The energy budget is fixed before choosing the graph or the trace. -/
theorem uniform_graph (D M L : ℝ) (H : Set State) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ → ℝ) (u : ℝ → State),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ u →
      (∀ x, D ≤ |x| → u x = rest) → (∀ x, D ≤ |x| → deriv R x = 0) →
      (∀ x, GraphRestart.profile R u x ∈ H) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k u x‖ ≤ M) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ L) →
      SliceBound ax Cauchy.Native.volume (fun _ => rest) H (GraphRestart.lift R u) 0 B := by
  obtain ⟨B,hB,h⟩ := uniform D (‖decode‖ * M + L * ‖axis‖) H
  refine ⟨B,hB,?_⟩
  intro R u hR hu tail flat hH hM hL
  exact h _ (GraphRestart.profile_smooth hR hu) (profile_tail tail flat) hH
    (profile_bound hR hu hM hL)

end MHDFourCusp.MHD.GraphSlice
end
