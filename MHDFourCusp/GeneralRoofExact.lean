import MHDFourCusp.GeneralRoofBands
import MHDFourCusp.FormationFace

/-!
# The exact boundary and control below the roof, including tied times
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHDFourCusp.Cauchy (contacts SurfaceData Height under face top event_mem_iff Admissible)
open MHDFourCusp.Cauchy.CuspRoof (times roof vanish away peak peak_zero peak_strict)
open scoped ContDiff

variable {B : ℝ → ℝ} {h : ℝ} {w τ : Family → ℝ} {S X : SurfaceData}
  {P : FullBoundary.Problem 2 MHD.State} {u : Development P}
  {A : Set (Cartesian.Space 2)}

theorem band_face (hh : 0 < h) (adm : Admissible (MHDFourCusp.Cauchy.CuspRoof.roof B h w S X))
    (pos : ∀ i y, 0 < S i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i) (sep : DisjointBands w X)
    (old : ∀ x y t, 0 ≤ t → t < B x-h/2 → event t x y ∈ A)
    (new : ∀ i x y, |x-X i y| < w i → ∀ t ∈ Ico 0 (times τ h S i y), event t x y ∈ A)
    (sub : A ⊆ u.dom) (impact : ∀ i y, event (times τ h S i y) (X i y) y ∉ u.dom) :
    let R := MHDFourCusp.Cauchy.CuspRoof.roof B h w S X
    under R ⊆ A ∧ face R ∩ frontier u.dom = contacts (times τ h S) X ∧
      face R \ u.dom = contacts (times τ h S) X ∧
      (∀ i y, R (X i y) y = times τ h S i y) ∧ face R \ contacts (times τ h S) X ⊆ A := by
  intro R
  have cols := band_column hh pos wide flat sep old new
  have center := band_center (h := h) (S := S) wide flat sep
  have below : under R ⊆ A := by
    intro p hp
    have on := cols (Cartesian.longitudinal 2 p) (FullAtlas.transverse p) hp.1 hp.2.le
      (fun eq => (hp.2.ne eq).elim)
    rwa [event_coordinates] at on
  have regular : face R \ contacts (times τ h S) X ⊆ A := by
    rintro p ⟨hp,no⟩
    have alive := (adm.positive _ _).trans_eq (show Cartesian.time 2 p = top R p from hp).symm
    have on := cols (Cartesian.longitudinal 2 p) (FullAtlas.transverse p) alive.le
      (le_of_eq hp) (fun _ => by rw [event_coordinates]; exact no)
    rwa [event_coordinates] at on
  have miss : face R \ u.dom = contacts (times τ h S) X := by
    ext p
    constructor
    · rintro ⟨hp,out⟩
      exact by_contra fun no => out (sub (regular ⟨hp,no⟩))
    rintro ⟨i,y,rfl⟩
    refine ⟨?_,impact i y⟩
    change Cartesian.time 2 (event _ _ _) = top R (event _ _ _)
    simp only [top,FullAtlas.time_event,FullAtlas.long_event,FullAtlas.transverse_event,R,center]
  exact ⟨below,(MHDFourCusp.Cauchy.exact_frontier adm (below.trans sub)).trans miss,
    miss,center,regular⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.band_face
