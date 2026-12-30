import MHDFourCusp.CollarDecodeRectangle
import FriedrichsNativeTimeShift

/-! Move a native cylinder solution to its true entrance time and
longitudinal center. The derivative of the translation is the
identity, so no constants enter either the equation or periodicity. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp FullShear Cartesian LocalConstruction Strip Set Filter Topology
open scoped ContDiff Topology
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def centerShift (c : ℝ) (z : Space 2) := z-c • e (some 0)

@[simp] theorem centerShift_time (c : ℝ) (z : Space 2) : time 2 (centerShift c z) = time 2 z := by
  simp [centerShift,time,e]

theorem centerShift_deriv (c : ℝ) (z : Space 2) :
    HasFDerivAt (centerShift c) (ContinuousLinearMap.id ℝ (Space 2)) z :=
  (hasFDerivAt_id z).sub_const _

theorem native_center_lift (c s ρ : ℝ) (hρ : 0 < ρ)
    (V : ℝ × Cylinder3 p q → Aux)
    (hs : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) (Ioo (-ρ) ρ ×ˢ univ))
    (he : ∀ t ∈ Ioo (-ρ) ρ, ∀ y : Point 2,
      let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
      fderiv ℝ g (t,y) (1,0) +
        ∑ j : Fin 3, (Fin.cases longitudinal transverse : Fin 3 → Aux → Aux →L[ℝ] Aux) j (g (t,y))
          (fderiv ℝ g (t,y) (0,ax j)) = 0) :
    ∃ F : Space 2 → Aux, ContDiff ℝ ∞ F ∧
      (∀ j : Fin 2, Function.Periodic F ((![p,q] : Fin 2 → ℝ) j • e (some j.succ))) ∧
      (∀ z, |time 2 z-s| ≤ ρ/4 → F z = V (time 2 z-s,cover3 (spaceProj 2 (centerShift c z)))) ∧
      (∀ z, |time 2 z-s| < ρ/4 → equation longitudinal transverse F z) := by
  obtain ⟨F,hF,hPer,hV,hP⟩ := cylinder_solution_native_at (p := p) (q := q)
    (![p,q] : Fin 2 → ℝ) rfl rfl longitudinal transverse V hρ s hs he
  refine ⟨F ∘ centerShift c,hF.comp (contDiff_id.sub contDiff_const),?_,?_,?_⟩
  · intro j z
    have hx : centerShift c (z+(![p,q] : Fin 2 → ℝ) j • e (some j.succ)) =
        centerShift c z+(![p,q] : Fin 2 → ℝ) j • e (some j.succ) := by
      unfold centerShift
      abel
    exact (congrArg F hx).trans (hPer j _)
  · intro z hz
    have hz' := abs_le.mp hz
    have ht : time 2 (centerShift c z) ∈ Icc (s-ρ/4) (s+ρ/4) := by
      rw [centerShift_time]
      exact ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩
    simpa only [Function.comp_apply,centerShift_time] using hV (centerShift c z) ht
  · intro z hz
    have hz' := abs_lt.mp hz
    have ht : time 2 (centerShift c z) ∈ Ioo (s-ρ/4) (s+ρ/4) := by
      rw [centerShift_time]
      exact ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩
    have hf := ((hF.differentiable (by simp) _).hasFDerivAt.comp z
      (centerShift_deriv c z)).fderiv
    simpa only [equation,hf,Function.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hP (centerShift c z) ht

end MHDFourCusp.MHD.CollarScaled
end
#print axioms MHDFourCusp.MHD.CollarScaled.native_center_lift
