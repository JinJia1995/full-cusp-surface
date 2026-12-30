import MHDFourCusp.GeneralEntranceRecognize

/-!
# Differentiation in the actual pressure coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryCalculus) "Σ₁" => Sample c i B J N k n

open PressureWord (step_smooth)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diff_near {f : Point → E} {x : Point} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ g => g.differentiableAt le_rfl

theorem returning (s : Σ₁) {P : Point → Prop} (h : ∀ᶠ y in 𝓝 s.raw, P y) :
    ∀ᶠ y in 𝓝 s.target, P (s.returnMap y) :=
  s.return_smooth.continuousAt.eventually (by rwa [s.return_at])

def correction (s : Σ₁) (j : Index) (y : Point) :=
  (PressureRows.label (Cartesian.e j) - step j s.signal y)*(s.divisor y)⁻¹

theorem return_diff (s : Σ₁) (j : Index) :
    ∀ᶠ y in 𝓝 s.target, fderiv ℝ s.returnMap y (Cartesian.e j) =
      Cartesian.e j + s.correction j (s.returnMap y) • db := by
  have pos : ∀ᶠ y in 𝓝 s.raw, 0 < s.divisor y :=
    (step_smooth s.smooth_signal normalIndex).continuousAt.eventually
      (lt_mem_nhds s.divisor_pos)
  filter_upwards [diff_near s.raw_inverse.choose_spec.1,
    diff_near s.return_smooth,s.returning pos,s.returning (diff_near s.smooth_signal),
    s.return_level.eventuallyEq_nhds] with y h dr hp hu eq
  have v := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (Cartesian.e j)
  rw [fderiv_comp y hu dr,PressureRows.label.fderiv,ContinuousLinearMap.comp_apply] at v
  have g : fderiv ℝ s.returnMap y (Cartesian.e j) =
      Cartesian.e j + (fderiv ℝ s.raw_inverse.choose y (Cartesian.e j) -
        PressureRows.label (Cartesian.e j)) • db := change_diff h _
  rw [g,map_add,map_smul,smul_eq_mul] at v
  rw [g]
  congr 2
  unfold correction
  rw [← div_eq_mul_inv,eq_div_iff hp.ne']
  exact eq_sub_of_add_eq' v

theorem returning_derivative (s : Σ₁) {f : Point → E} (hf : ContDiffAt ℝ ∞ f s.raw)
    (j : Index) :
    step j (f ∘ s.returnMap) =ᶠ[𝓝 s.target]
      (fun y => step j f y + s.correction j y • step normalIndex f y) ∘ s.returnMap := by
  filter_upwards [diff_near s.return_smooth,s.returning (diff_near hf),s.return_diff j]
    with y h hr hd
  change fderiv ℝ (f ∘ s.returnMap) y (Cartesian.e j) = _
  rw [fderiv_comp y hr h,ContinuousLinearMap.comp_apply,hd,map_add,map_smul]
  rfl

theorem returning_label (s : Σ₁) {f : Point → E} (hf : ContDiffAt ℝ ∞ f s.raw) :
    step normalIndex (f ∘ s.returnMap) =ᶠ[𝓝 s.target]
      (fun y => (s.divisor y)⁻¹ • step normalIndex f y) ∘ s.returnMap := by
  have pos : ∀ᶠ y in 𝓝 s.raw, 0 < s.divisor y :=
    (step_smooth s.smooth_signal normalIndex).continuousAt.eventually
      (lt_mem_nhds s.divisor_pos)
  filter_upwards [s.returning_derivative hf normalIndex,s.returning pos] with y h hy
  have eq : s.correction normalIndex (s.returnMap y) = (s.divisor (s.returnMap y))⁻¹ - 1 := by
    change (PressureRows.label db - s.divisor _) * _ = _
    rw [PressureRows.label_b,sub_mul,one_mul,mul_inv_cancel₀ hy.ne']
  simp only [h,Function.comp_apply,eq,sub_smul,one_smul,add_sub_cancel]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.diff_near
#print axioms MHDFourCusp.MHD.General.Entry.Sample.returning
#print axioms MHDFourCusp.MHD.General.Entry.Sample.return_diff
#print axioms MHDFourCusp.MHD.General.Entry.Sample.returning_derivative
#print axioms MHDFourCusp.MHD.General.Entry.Sample.returning_label
