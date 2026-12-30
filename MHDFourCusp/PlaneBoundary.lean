import MHDFourCusp.PlaneFormation
import MHDFourCusp.PlaneDevelopment

/-!
# The four incoming surfaces in one greatest development

The transverse coordinate is quantified after the development. The full
state region is the positive-pressure set. Only the subregion constructed
in the plane argument uses the smaller speed neighborhood.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD PlaneRays Family Set Filter Topology

variable {ε η D r : ℝ} {C t a x : Family → ℝ}
  {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}

theorem PlaneFormation.label (h : PlaneFormation ε η D r C T U t a x)
    (hr : r ≤ 1) (i : Family) : |a i| ≤ 18 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := (h.hit i).trace
  have ha : a i ∈ Ioo (firstLabel i-r) (firstLabel i+r) := hc.interior
  have hb := abs_le.mp (first_label_bound i)
  apply abs_le.mpr
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem PlaneFormation.incoming (h : PlaneFormation ε η D r C T U t a x)
    (hr : r ≤ 1) (i : Family) : Incoming T (X U i) (a i) (t i) := by
  have ht := (div_pos PlaneEndpoint.gap_pos h.endpoints.separation.positive).trans
    (h.endpoints.separation.start i)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact (h.attained i s _ (Ioo_subset_Ico_self hs) (h.label hr i)).below

/-- The leading vector is independent of the transverse coordinate. -/
def Coefficient (d : Development (planeProblem ε)) (U : PlaneRays.Profile)
    (i : Family) (a t : ℝ) : Prop :=
  ∃ z ∈ oblique, (-(genuine i z)⁻¹) • column i z ≠ 0 ∧
    Tendsto (fun s => U (s,X U i (s,a))) (𝓝[<] t) (𝓝 z) ∧ ∀ y : Y 2,
    Tendsto (fun s => (t-s) • fderiv ℝ d.sol (event s (X U i (s,a)) y) (e (some 0)))
      (𝓝[<] t) (𝓝 ((-(genuine i z)⁻¹) • column i z))

theorem PlaneFormation.rate (h : PlaneFormation ε η D r C T U t a x) (hr : r ≤ 1)
    {d : Development (planeProblem ε)} (hd : Greatest d) (i : Family) :
    Coefficient d U i (a i) (t i) := by
  obtain ⟨_,_,_,_,_,z,_,_,_,_,_,_,hi⟩ := (h.hit i).trace
  exact ⟨z,hi.dom,hi.coefficient_ne,hi.value,
    h.regular.rate h.safe (h.incoming hr i) hi.coefficient d hd⟩

structure PlaneBoundary (ε η D r : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : PlaneRays.Profile) (t a x : Family → ℝ) (d : Development (planeProblem ε)) :
    Prop where
  formation : PlaneFormation ε η D r C T U t a x
  greatest : Greatest d
  union_dom : d.dom = unionDom (planeProblem ε)
  covered : Cauchy.under (fun x _ => T x) ⊆ d.dom
  agree : EqOn d.sol (planeLift U) (Cauchy.under (fun x _ => T x))
  order : t rightFast < t rightSlow ∧ t rightSlow < t leftSlow ∧ t leftSlow < t leftFast
  contact : ∀ i, T (x i) = t i
  boundary : ∀ i, ∀ y : Y 2, event (t i) (x i) y ∈ frontier d.dom ∧
    event (t i) (x i) y ∉ d.dom ∧ ∀ s, event s (x i) y ∈ d.dom ↔ s ∈ Ico 0 (t i)
  coefficient : ∀ i, Coefficient d U i (a i) (t i)

theorem PlaneFormation.boundary (h : PlaneFormation ε η D r C T U t a x)
    (hr : r ≤ 1) :
    ∃ d : Development (planeProblem ε), PlaneBoundary ε η D r C T U t a x d := by
  obtain ⟨d,hd,hu,hc,ha,hs⟩ := h.regular.maximal h.safe
  exact ⟨d,h,hd,hu,hc,ha,h.endpoints.separation.order,
    fun i => h.regular.top_eq (h.hit i).singular (h.incoming hr i),
    fun i => hs _ _ _ _ (h.hit i).singular (h.incoming hr i),h.rate hr hd⟩

/-- Four distinct magnetosonic families, four different times, one initial
profile and one greatest classical development on the periodic cylinder. -/
theorem four_families :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x d, PlaneBoundary ε 1 D r C T U t a x d := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := plane_formation zero_lt_one
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨T,U,t,a,x,hf⟩ := he
  exact ⟨T,U,t,a,x,hf.boundary hr'⟩

end MHDFourCusp.Regional
end
