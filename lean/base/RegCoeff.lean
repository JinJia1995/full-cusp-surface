import EntryTransfer

/-!
# Bounds for the differentiated coefficients on a regular region

The temporal derivative of the symmetrizer is needed in the energy
identity. Use the equation at the given point to estimate the time
derivative of the solution by its spatial derivatives. The constants
are chosen on the compact state range before fixing the solution.
-/
namespace Cusp.Reg
open Chain LocalEnergy
noncomputable section

variable {D E Y κ J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem coeff_compact {W : Set E} {A : E → Y}
    (hw : IsCompact W) (ha : ∀ z ∈ W, ContDiffAt ℝ 1 A z) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ W, ‖A z‖ ≤ R ∧ ‖fderiv ℝ A z‖ ≤ R := by
  have h₁ : ContinuousOn A W := fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ A) W := fun z hz =>
    ((ha z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := hw.exists_bound_of_continuousOn h₁
  obtain ⟨c,hc⟩ := hw.exists_bound_of_continuousOn h₂
  refine ⟨max 0 (max b c),le_max_left _ _,?_⟩
  intro z hz
  exact ⟨(hb z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hc z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem coeff_chain (e : κ → D) (k : κ) {A : E → Y} {u : D → E} {x : D}
    {R L : ℝ} (ha : ContDiffAt ℝ 1 A (u x)) (hu : DifferentiableAt ℝ u x)
    (hd : ‖fderiv ℝ A (u x)‖ ≤ R) (h : ‖directional e k u x‖ ≤ L) :
    ‖directional e k (A ∘ u) x‖ ≤ R * L := by
  rw [directional,fderiv_comp x (ha.differentiableAt le_rfl) hu,
    ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hd h (norm_nonneg _) ((norm_nonneg _).trans hd))

variable [Fintype J]

theorem coeff_uniform (e : κ → D) (t : κ) (σ : J → κ)
    {W : Set E} {B : E → Form E} {F : J → E → Form E} {C : J → E → E →L[ℝ] E}
    (L : ℝ) (hw : IsCompact W) (hb : ∀ z ∈ W, ContDiffAt ℝ 1 B z)
    (hf : ∀ j, ∀ z ∈ W, ContDiffAt ℝ 1 (F j) z)
    (hc : ∀ j, ∀ z ∈ W, ContDiffAt ℝ 1 (C j) z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : D → E) (x : D), DifferentiableAt ℝ u x → u x ∈ W →
      (∀ j, ‖directional e (σ j) u x‖ ≤ L) →
      directional e t u x + ∑ j, C j (u x) (directional e (σ j) u x) = 0 →
      ‖B (u x)‖ ≤ M ∧ ‖directional e t (B ∘ u) x‖ ≤ M ∧
        ∀ j, ‖directional e (σ j) (F j ∘ u) x‖ ≤ M := by
  obtain ⟨R,hR,hB⟩ := coeff_compact hw hb
  choose P hP using fun j => coeff_compact hw (hf j)
  choose Q hQ using fun j => coeff_compact hw (hc j)
  let T := ∑ j, Q j * |L|
  let S := ∑ j, P j * |L|
  let M := max R (max (R*T) S)
  have hRM : R ≤ M := le_max_left _ _
  have hTM : R*T ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hSM : S ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,hR.trans hRM,?_⟩
  intro u x hu hx grad eq
  have hgrad (j) := (grad j).trans (le_abs_self L)
  have ht : ‖directional e t u x‖ ≤ T := by
    rw [eq_neg_of_add_eq_zero_left eq,norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact ((C j (u x)).le_opNorm _).trans
      (mul_le_mul (((hQ j).2 _ hx).1) (hgrad j) (norm_nonneg _) (hQ j).1)
  refine ⟨((hB _ hx).1).trans hRM,
    (coeff_chain e t (hb _ hx) hu (hB _ hx).2 ht).trans hTM,?_⟩
  intro j
  have hjs : P j * |L| ≤ S := Finset.single_le_sum (f := fun i => P i * |L|)
    (fun i _ => mul_nonneg (hP i).1 (abs_nonneg _)) (Finset.mem_univ j)
  exact (coeff_chain e (σ j) (hf j _ hx) hu ((hP j).2 _ hx).2 (hgrad j)).trans
    (hjs.trans hSM)

end
end Cusp.Reg
