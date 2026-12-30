import MHDFourCusp.GeneralPlaneSeparation
import MHDFourCusp.GeneralGraphRegular

/-!
# Four plane faces on a single physical graph

Each limiting longitude lies on the top. A smooth continuation there
would contradict the nonzero coefficient along the physical ray.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction
open PlaneRays (Background X)
open Regional (Attained)
open PlaneEndpoint (Singular)
open scoped ContDiff

theorem top_of_singular {b ε t a x : ℝ} {φ : ℝ → State} {R : ℝ → ℝ}
    {U : PlaneRays.Profile} {i : Family} (patch : Patch b φ ε R U)
    (ht : 0 ≤ t) (hx : t ≤ R x) (h : Singular U (X U i) a t x) : R x = t := by
  refine le_antisymm (le_of_not_gt ?_) hx
  intro lt
  have smooth : ContDiffAt ℝ ∞ U (t,x) := (patch.2.2.2.2 (t,x) ⟨ht,lt⟩).self_of_nhds
  exact h.2 ⟨U,smooth.of_le (by decide),Eventually.of_forall fun _ => Filter.EventuallyEq.rfl⟩


structure PlaneFace (i : Family) (b : ℝ) (d : Localization.Profile)
    (A s W E δ r C ε : ℝ) (R : ℝ → ℝ) (U : PlaneRays.Profile)
    (t a x : ℝ) : Prop where
  late : s ≤ d.time ε - δ
  interval : t ∈ Ioo (d.time ε - δ) (d.time ε + δ)
  wall : ∀ y, |y-x| ≤ W → t ≤ R y
  top : R x = t
  attained : ∀ y z, y ∈ Ico 0 t → |z| ≤ A → Attained R U i y z
  location : |t-d.time ε| + |a-d.a₀| + |x-d.position ε| ≤ C*ε
  shift : |a-(d.a₀+ε*d.β)| ≤ C*ε^2
  singular : Singular U (X U i) a t x
  cusp : PlaneCusp d i b E δ r (genuine i (background b)) ε t C (Icc (-A) A)
    (principal d δ ε t A) U (X U i) a x

/-- The four faces belong to one graph. The last field compares
the spacings with an arbitrary continuous graph avoiding the zeros. -/
structure FourPlane (b : ℝ) (φ : ℝ → State) (d : Family → Localization.Profile)
    (A s W L E δ r C ε : ℝ) (K : Set State) (R : ℝ → ℝ) (U : PlaneRays.Profile)
    (t a x : Family → ℝ) : Prop where
  patch : Patch b φ ε R U
  background : Background R U b K
  cap : ∀ y, R y ≤ L/ε
  face : ∀ i, PlaneFace i b (d i) A s W E δ r C ε R U (t i) (a i) (x i)
  separated : Separated U A t x

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.top_of_singular
