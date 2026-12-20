import FriedrichsStateExtension
import FriedrichsEuclideanForm

namespace Cusp.LocalConstruction
open Set Metric
open scoped ContDiff NNReal InnerProductSpace
noncomputable section

private theorem blend_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : ℝ) (M B : W) : M + a • (B - M) = a • B + ((1 : ℝ) - a) • M := by
  rw [smul_sub, sub_smul, one_smul]
  abel

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → Cusp.LocalEnergy.Form E} {Ω : Set E}

/-- Localize the evolution coefficients without losing symmetry in the
transition region. The symmetrizer is extended with a wider cutoff. -/
theorem symmetric_system_extension (sys : Cusp.Branch.Symmetric A D B Ω)
    {H : Set E} (hH : IsCompact H) (hHΩ : H ⊆ Ω) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ (A' : E → E →L[ℝ] E) (D' : Fin n → E → E →L[ℝ] E)
      (B' : E → Cusp.LocalEnergy.Form E),
      Cusp.Branch.Symmetric A' D' B' univ ∧
      EqOn A' A (thickening δ H) ∧ (∀ j, EqOn (D' j) (D j) (thickening δ H)) ∧
      EqOn B' B (thickening δ H) ∧ HasCompactSupport A' ∧ (∀ j, HasCompactSupport (D' j)) ∧
      HasCompactSupport (fun x => B' x - euclideanStateForm E) := by
  obtain ⟨r, hr, hrΩ⟩ := hH.exists_cthickening_subset_open sys.domain hHΩ
  let δ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let V := thickening (2*δ) H
  let W := thickening r H
  let S := cthickening δ H
  let K := cthickening (2*δ) H
  have hSV : S ⊆ V := cthickening_subset_thickening' (by positivity) (by linarith) _
  have hKW : K ⊆ W := cthickening_subset_thickening' hr (by dsimp [δ]; linarith) _
  have hKΩ : K ⊆ Ω := (cthickening_mono (show 2*δ ≤ r by dsimp [δ]; linarith) H).trans hrΩ
  obtain ⟨χ, hχsupp, hχ, hχI, hχS⟩ := exists_state_cutoff isClosed_cthickening
    (isOpen_thickening (δ := 2*δ) (E := H)) hSV
  obtain ⟨η, hηsupp, hη, hηI, hηK⟩ := exists_state_cutoff isClosed_cthickening
    (isOpen_thickening (δ := r) (E := H)) hKW
  have hcχ : tsupport χ ⊆ K := by
    rw [tsupport, hχsupp]
    exact closure_thickening_subset_cthickening _ _
  have hcη : tsupport η ⊆ cthickening r H := by
    rw [tsupport, hηsupp]
    exact closure_thickening_subset_cthickening _ _
  let A' := fun x => χ x • A x
  let D' := fun j x => χ x • D j x
  let M : Cusp.LocalEnergy.Form E := euclideanStateForm E
  let B' := fun x => M + η x • (B x - M)
  have blend (x : E) : B' x = η x • B x + (1-η x) • M := blend_eq (η x) M (B x)
  have hB1 (x : E) (hx : η x = 1) : B' x = B x := by
    change M + η x • (B x - M) = B x
    rw [hx, one_smul]
    abel
  have smA : ContDiff ℝ ∞ A' := contDiff_state_smul hχ (hcχ.trans hKΩ) sys.longitudinal
  have smD (j) : ContDiff ℝ ∞ (D' j) :=
    contDiff_state_smul hχ (hcχ.trans hKΩ) (sys.transverse j)
  have smB : ContDiff ℝ 1 B' := contDiff_const.add <|
    contDiff_state_smul (hη.of_le (by simp)) (hcη.trans hrΩ)
      (fun x hx => (sys.metric x hx).sub contDiffAt_const)
  have hηχ {x : E} (hx : χ x ≠ 0) : η x = 1 :=
    hηK x (hcχ (subset_closure (show x ∈ Function.support χ from hx)))
  have hb {x : E} (hx : η x ≠ 0) : x ∈ Ω :=
    hrΩ (hcη (subset_closure (show x ∈ Function.support η from hx)))
  have hM (v w : E) : M v w = ⟪v,w⟫_ℝ := rfl
  have hpos (x v : E) (hv : v ≠ 0) : 0 < B' x v v := by
    have hv' : 0 < M v v := by rw [hM]; exact real_inner_self_pos.mpr hv
    rw [blend x]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    by_cases hx : η x = 0
    · simpa [hx] using hv'
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (lt_of_le_of_ne (hηI x).1 (Ne.symm hx)) (sys.positive x (hb hx) v hv))
        (mul_nonneg (sub_nonneg.mpr (hηI x).2) hv'.le)
  have hsym (x v w : E) : B' x v w = B' x w v := by
    rw [blend x]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    by_cases hx : η x = 0
    · simpa [hx, hM] using real_inner_comm w v
    · rw [sys.symmetry x (hb hx) v w, hM, hM, real_inner_comm v w]
  have adj (a : E → E →L[ℝ] E)
      (ha : ∀ x ∈ Ω, ∀ v w, B x (a x v) w = B x v (a x w))
      (x v w : E) : B' x ((χ x • a x) v) w = B' x v ((χ x • a x) w) := by
    by_cases hx : χ x = 0
    · simp [hx]
    · have hy := hηχ hx
      have hxΩ := hKΩ (hcχ (subset_closure (show x ∈ Function.support χ from hx)))
      simpa [hB1 x hy, ContinuousLinearMap.map_smul, ContinuousLinearMap.smul_apply] using
        congrArg (fun z : ℝ => χ x * z) (ha x hxΩ v w)
  refine ⟨δ, hδ, A', D', B', ⟨isOpen_univ, fun _ _ => smB.contDiffAt,
    fun x _ => hpos x, fun x _ => hsym x, fun _ _ => smA.contDiffAt,
    fun j _ _ => (smD j).contDiffAt, fun x _ => adj A sys.adjA x,
    fun j x _ => adj (D j) (sys.adjD j) x⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [A', hχS x (thickening_subset_cthickening _ _ hx)]
  · intro j x hx
    simp [D', hχS x (thickening_subset_cthickening _ _ hx)]
  · intro x hx
    have hh := hηK x (cthickening_mono (show δ ≤ 2*δ by linarith) H
      (thickening_subset_cthickening _ _ hx))
    exact hB1 x hh
  · exact hH.cthickening.of_isClosed_subset isClosed_closure
      ((tsupport_state_smul A).trans hcχ)
  · intro j
    exact hH.cthickening.of_isClosed_subset isClosed_closure
      ((tsupport_state_smul (D j)).trans hcχ)
  · have heq : (fun x => B' x - M) = fun x => η x • (B x - M) := by
      funext x
      exact add_sub_cancel_left M _
    change HasCompactSupport (fun x => B' x - M)
    rw [heq]
    exact (hH.cthickening (r := r)).of_isClosed_subset isClosed_closure
      ((tsupport_state_smul (χ := η) (fun x => B x - M)).trans hcη)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.symmetric_system_extension
