import MHDFourCusp.PressureLabelSlope
import MHDFourCusp.PressureCorrection
import GeoRange
import GeoFormCost
import GeoSourceBound

/-!
# The cost of the geometric flux

Estimate the forms along the actual pressure coordinates. Only local
smoothness is used at the point in question. The cost of the reduced
normal form uses the one dimensional bound on the label derivative of J.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

open StripNorm (GeoRange GeoFormCost geoRegular geoNormal derivativeNorm geoRegular_smooth
  geoNormal_smooth derivativeNorm_bound)
open PressureEnergy (Dir partialD)

variable {P F B : ℝ}

def forms (q : Chart) (α : Word) (x : Point) :=
  GeoFlux.forms (Top.c q x) (Top.A q x)
    ((Top.base q).curve (field q α) x) ((Top.base q).S x)

theorem geo_bounds (h : Smooth q x) (g : GeoRange (symbols q.e) K D P)
    (hk : state q x ∈ K) (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (hj : q.J x ≤ 1) :
    GeoBounds.Bounds (Top.c q x) (Geometry.variation q x) P := by
  have hv := g.first.bounds _ hk
  have hs := h.regular.smooth
  have hri := g.slopes _ hk
  have eq : (symbols q.e).coeff (state q x) = Top.c q x := rfl
  rw [eq] at hri
  refine ⟨h.valid.positive.le,hj.trans g.first.one,hv.polar,hv.slope,hri,
    ?_,?_,?_,?_,g.first.one⟩
  · intro j
    rw [← Real.norm_eq_abs]
    exact h.partial_bound hs.J hd hv.dJ j
  · exact h.partial_bound hs.R hd hv.dR
  · exact h.partial_bound hs.V hd hv.dV
  · intro j
    refine le_trans (Finset.sum_le_sum ?_) (g.changes _ hk)
    intro i _
    exact h.partial_bound (hs.Ri i) hd le_rfl j

theorem forms_cost (h : Smooth q x)
    (s : GeoFormCost (symbols q.e) Top.form K D P F)
    (hk : state q x ∈ K) (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (α : Word) :
    GeoBounds.cost (forms q α x) P ≤ F := by
  let z := state q x
  let f := forms q α x
  let m := symbols q.e
  have hb := s.regular _ hk
  have hs := s.metric _ hk
  have hp : 0 ≤ GeoBounds.factor P := by
    have hP := s.nonneg
    unfold GeoBounds.factor
    positivity
  have ha (j : Dir) : (‖f.dA j‖ + 2 * ‖f.A j‖) * GeoBounds.factor P * P ≤
      (derivativeNorm (geoRegular m Top.form j) z * D +
        2 * ‖geoRegular m Top.form j z‖) * GeoBounds.factor P * P := by
    have hv : ‖f.dA j‖ ≤ derivativeNorm (geoRegular m Top.form j) z * D := by
      let T := geoRegular m Top.form j
      have he : f.dA j = fderiv ℝ T z (gradient (state q) x (index j)) :=
        h.partial_comp ((geoRegular_smooth hb hs j).differentiableAt le_rfl) j
      rw [he]
      exact derivativeNorm_bound T _ (hd _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add hv le_rfl) hp) s.nonneg
  have hn : ‖f.dS‖ ≤ derivativeNorm (geoNormal m Top.form) z * D := by
    let T := geoNormal m Top.form
    have he : f.dS = fderiv ℝ T z (gradient (state q) x normalIndex) :=
      h.partial_comp ((geoNormal_smooth hb hs).differentiableAt le_rfl) .a
    rw [he]
    exact derivativeNorm_bound T _ (hd _)
  refine le_trans ?_ (s.bound _ hk)
  exact add_le_add (add_le_add (add_le_add (ha .t) (ha .a))
    (Finset.sum_le_sum fun i _ => ha (.y i)))
      (mul_le_mul_of_nonneg_right (add_le_add hn le_rfl) (sq_nonneg _))

def geoCost (P F B : ℝ) := GeometryCost.multiplier (Fin 2) P F (Real.sqrt (2 * B))

theorem coefficient_bound (h : Smooth q x)
    (g : GeoRange (symbols q.e) K D P)
    (s : GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (hk : state q x ∈ K)
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D) (hj : q.J x ≤ 1)
    (hb : |Top.dJ q x .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J x))
    {m : ℝ} (hm : 0 < m) (hi : m ≤ q.J x)
    (N : ℕ) (α : Word) :
    |Geometry.coefficient q α x| ≤ geoCost P F B * m ^ (-(1:ℝ)/2) * raw q N α x := by
  have hf : GeometryCost.Setup (fun _ : Unit => q.J x) (fun _ => Top.c q x)
      (fun _ => Geometry.variation q x) (fun _ => forms q α x)
      P F (Real.sqrt (2*B)) :=
    ⟨s.nonneg,hF,Real.sqrt_nonneg _,fun _ => rfl,fun _ => geo_bounds h g hk hd hj,
      fun _ => forms_cost h s hk hd α,fun _ => hb⟩
  exact hf.coefficients hm (hi.trans hj) (fun _ => hi) () N α.length
    (jet α (state q) x) (jet α q.Φ x)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
