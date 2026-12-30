import MHDFourCusp.FieldComposition
import MHDFourCusp.FieldInteraction

/-!
# Field derivatives of waves for varying pressure profiles
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {f : ℝ → ℝ}
    {φ : I → ℝ → State} {a : I → ℝ} {D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields)
    (h : ∀ s, PlaneProfile (φ s)) (hj : LabelJets φ) (ha : Continuous a)
include hf hb h hj ha

theorem ray_jets (i j : Family) :
    LabelJets (fun p : I × ℝ => fun x =>
      deriv (projection (f x) (φ p.1) j)
        (a p.1 + (c (f x) i - c (f x) j)*p.2)) := by
  simp_rw [projection_deriv (h _)]
  have ray : LabelJets (fun p : I × ℝ => fun x =>
      a p.1 + (c (f x) i - c (f x) j)*p.2) :=
    (LabelJets.const (ha.comp continuous_fst)).add
      ((fixed ((speed_parameter hf hb i).sub (speed_parameter hf hb j))).mul
        (LabelJets.const continuous_snd))
  exact (fixed (rest_parameter hf hb (magnetosonicRow_smooth j))).clm_apply
    (compose (hj.slope.param continuous_fst) ray)

theorem source_jets (i : Family) :
    LabelJets (fun p : I × ℝ => fun x => amplitudeSource (f x) (φ p.1) i (a p.1) p.2) := by
  unfold amplitudeSource
  apply LabelJets.sum
  intro j _
  apply LabelJets.sum
  intro k _
  simp_rw [overlap_eq]
  exact (fixed (rest_parameter hf hb (PlaneEquations.pair_smooth i j k))).mul
    ((ray_jets hf hb h hj ha i j).mul (ray_jets hf hb h hj ha i k))

theorem interaction_jets (hd : 0 ≤ D)
    (hs : ∀ s y, D < |y| → φ s y = 0) (i : Family) :
    LabelJets (fun s x => V₂ (f x) (φ s) i (a s)) := by
  simp_rw [← amplitude_integral (hb _) (h _) hd (hs _) i _ le_rfl]
  refine LabelJets.add ?_ ((source_jets hf hb h hj ha i).integral (by positivity))
  have H := rest_parameter hf hb (H := fderiv ℝ (magnetosonicRow i))
    (fun hu => (magnetosonicRow_smooth i hu).fderiv_right (m := ∞) (by simp))
  have p := continuous_id.prodMk ha
  exact ((fixed H).clm_apply (LabelJets.const (hj.joint.comp p))).clm_apply
    (LabelJets.const (hj.slope.joint.comp p))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.ray_jets
#print axioms MHDFourCusp.MHD.General.SingleBump.source_jets
#print axioms MHDFourCusp.MHD.General.SingleBump.interaction_jets
