import MHDFourCusp.TiltedRestart27StripLimit
import MHDFourCusp.TiltedMovingTerminal

/-!
# Recover the normal derivative from closed-strip limits

The derivative at the upper face is the unique within derivative.
The inclusion of that face is tangential to the strip at all
interior labels, so the derivative of its restriction is an
ordinary two-sided Fréchet derivative.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber.Roof (Base slab open_slab unique_closed)
open PressureWord.Top.Joint.Fiber.Lifted (readSpacing)

/-- Inclusion of the top face in flattened coordinates. -/
def upperFace : Base →L[ℝ] X := (0 : Base →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Base)

def verticalJ : (X →L[ℝ] Q) →L[ℝ] ℝ := readSpacing.comp (ContinuousLinearMap.apply ℝ Q ea)

def slopeJ (g : X → X →L[ℝ] Q) : Base → ℝ := verticalJ ∘ g ∘ upperFace

variable {δ r k : ℝ} {G : X → X →L[ℝ] Q}
    {g : ℕ → X → X →L[ℝ] Q}

theorem upper_maps (hδ : 0 < δ) :
    MapsTo upperFace (slab (-r) r) (closedStrip (-r) r δ) :=
  fun _ hx => ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,hx⟩

theorem slope_smooth (hδ : 0 < δ) (h : ContDiffOn ℝ 10 G (closedStrip (-r) r δ)) :
    ContDiffOn ℝ 10 (slopeJ G) (slab (-r) r) :=
  verticalJ.contDiff.comp_contDiffOn (h.comp upperFace.contDiff.contDiffOn (upper_maps hδ))

theorem slope_deriv (hδ : 0 < δ) (h : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    {x : Base} (hx : x ∈ slab (-r) r) :
    fderiv ℝ (slopeJ G) x (0,1) =
      verticalJ (fderivWithin ℝ G (closedStrip (-r) r δ) (upperFace x) ea) := by
  have first := (h.differentiableOn (by decide) _ (upper_maps hδ hx)).hasFDerivWithinAt
  have step := first.comp x upperFace.hasFDerivAt.hasFDerivWithinAt (upper_maps hδ)
  have full := step.hasFDerivAt ((open_slab _ _).mem_nhds hx)
  exact DFunLike.congr_fun (verticalJ.hasFDerivAt.comp x full).fderiv ((0,1) : Base)

theorem within_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → X → E} {F : X → E} {v : ℕ → X} {y : X}
    (hy : y ∈ closedStrip (-r) r δ)
    (hv : ∀ᶠ j in along, v j ∈ closedStrip (-r) r δ)
    (lim : Tendsto (fun j => iteratedFDerivWithin ℝ 1 (f j) (closedStrip (-r) r δ) (v j))
      along (𝓝 (iteratedFDerivWithin ℝ 1 F (closedStrip (-r) r δ) y))) :
    Tendsto (fun j => fderivWithin ℝ (f j) (closedStrip (-r) r δ) (v j))
      along (𝓝 (fderivWithin ℝ F (closedStrip (-r) r δ) y)) := by
  have d := (tendsto_iff_dist_tendsto_zero.mp lim)
  rw [tendsto_iff_dist_tendsto_zero]
  refine d.congr' ?_
  filter_upwards [hv] with j hj
  exact dist_iteratedFDerivWithin_one (𝕜 := ℝ) (f j) F
    (unique_closed _ _ _ _ hj) (unique_closed _ _ _ _ hy)

theorem slope_limit (hδ : 0 < δ)
    (h : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    (good : ∀ᶠ j in along, ContDiffOn ℝ 10 (g j) (closedStrip (-r) r δ))
    {p : ℕ → Base} {x : Base} (hx : x ∈ slab (-r) r)
    (hp : ∀ᶠ j in along, p j ∈ slab (-r) r)
    (lim : Tendsto (fun j => iteratedFDerivWithin ℝ 1 (g j) (closedStrip (-r) r δ) (upperFace (p j)))
      along (𝓝 (iteratedFDerivWithin ℝ 1 G (closedStrip (-r) r δ) (upperFace x)))) :
    Tendsto (fun j => fderiv ℝ (slopeJ (g j)) (p j) (0,1))
      along (𝓝 (fderiv ℝ (slopeJ G) x (0,1))) := by
  have live := within_first (f := g) (v := upperFace ∘ p) (upper_maps hδ hx)
    (hp.mono fun _ hv => upper_maps hδ hv) lim
  rw [slope_deriv hδ h hx]
  refine (verticalJ.continuous.continuousAt.tendsto.comp (live.eval_const ea)).congr' ?_
  filter_upwards [hp,good] with j hj ok
  exact (slope_deriv hδ ok hj).symm

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.slope_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.slope_smooth
