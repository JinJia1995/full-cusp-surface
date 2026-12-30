import MHDFourCusp.RegularFace
import MHDFourCusp.EndpointLimits

/-!
# The plane theorem

The initial value is rest + ε • profile. Both entries of the perturbation
use the same fixed compactly supported bump. The result concerns the
greatest full-cone development in the positive-pressure state domain.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.Linearized PlaneRays Set Filter Topology Family
open scoped ContDiff

variable {ε η D r : ℝ} {C t a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
  {d : Development (planeProblem ε)}

/-- The domain is tested both on the upper graph and on horizontal slices.
The sharp time is the greatest length of a complete half-open slab. -/
structure PlaneConclusion (ε η D r : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : PlaneRays.Profile) (t a x : Family → ℝ) (d : Development (planeProblem ε)) :
    Prop extends PlaneBoundary ε η D r C T U t a x d where
  physical : Physical d
  initial : ∀ z y, d.sol (event 0 z y) = rest + ε • profile z
  tops : PlaneTops ε T U t x
  complete : ∀ s ∈ Ico 0 (t rightFast), ∀ z y, SmoothAt d (event s z y)
  lifespan : IsGreatest {s : ℝ | 0 ≤ s ∧ ∀ p, 0 ≤ time 2 p → time 2 p < s → p ∈ d.dom}
    (t rightFast)
  first : ∀ z y, event (t rightFast) z y ∉ d.dom ↔ z = x rightFast
  first_regular : ∀ z, z ≠ x rightFast → ∀ y, SmoothAt d (event (t rightFast) z y)
  face : ∀ z y, event (T z) z y ∉ d.dom ↔ ∃ i, z = x i
  face_regular : ∀ z, (∀ i, z ≠ x i) → ∀ y, SmoothAt d (event (T z) z y)
  time : ∀ i, |t i - (i.τ/ε + (timingData i).σ)| ≤ PlaneEndpoint.budget C * ε
  position : ∀ i, |x i - (i.c * t i + (timingData i).ξ)| ≤ PlaneEndpoint.budget C * ε
  label : ∀ i, |a i - (firstLabel i + ε * (timingData i).β)| ≤ PlaneEndpoint.budget C * ε^2

theorem Ready.conclusion (h : Ready ε η D r C T U t a x) :
    ∃ d, PlaneConclusion ε η D r C T U t a x d := by
  obtain ⟨d,hd⟩ := h.formation.boundary h.small
  refine ⟨d,hd,hd.physical,?_,h.tops,fun _ hs => h.slab hd.greatest hs.1 hs.2,
    h.whole hd.greatest,h.first_iff hd.greatest,fun _ => h.first_other hd.greatest,
    h.face_iff hd.greatest,fun _ => h.face_other hd.greatest,
    fun i => (h.formation.endpoints.close i).time,
    fun i => (h.formation.endpoints.close i).moving,
    fun i => (h.formation.endpoints.close i).shift⟩
  intro z y
  exact (d.trace _ (time_event _ _ _)).trans (Cauchy.initial_value _ _ _ _)

theorem plane_theorem :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x d, PlaneConclusion ε 1 D r C T U t a x d := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := ready zero_lt_one
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨T,U,t,a,x,hf⟩ := he
  exact ⟨T,U,t,a,x,hf.conclusion⟩

end MHDFourCusp.Regional
end
