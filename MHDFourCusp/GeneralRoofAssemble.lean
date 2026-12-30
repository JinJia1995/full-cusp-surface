import MHDFourCusp.GeneralRoofSites

/-!
# A common admissible roof with the four exact contact surfaces
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHDFourCusp.Cauchy (contacts SurfaceData Height under face top event_mem_iff Admissible)
open MHDFourCusp.Cauchy.CuspRoof (times vanish away peak peak_zero peak_strict)
open scoped ContDiff

variable {B : ℝ → ℝ} {h : ℝ} {w τ : Family → ℝ} {S X : SurfaceData}
  {P : FullBoundary.Problem 2 MHD.State} {u : Development P}
  {A : Set (Cartesian.Space 2)}

open Cusp.FullCover (Angles)
open MHDFourCusp.Cauchy (TorusPeriodic)
open CartesianEnergy.FiniteLimit (weak_lift)
variable {ε L W : ℝ} {T : SurfaceData} {x : Family → ℝ}

theorem commonRoof.admissible (hp : 0 < ε) (floor : ∀ y, 2*ε^50 < B y)
    (price : PlaneFlow.Slope B) (a : ∀ i, RoofSite ε W (τ i) (x i) (w i) (T i) (X i)) :
    Admissible (commonRoof B τ ε w T X) := by
  refine MHDFourCusp.Cauchy.CuspRoof.admissible (pow_pos hp 50) floor price
    (fun i z => ((a i).duration hp z).1) ?_ (fun i => (a i).turn) (fun i => (a i).slope hp)
  intro i j z
  exact congrArg (fun t => t-(τ i-ε^50)) (periodic_turn (a i).periodic j z)

theorem commonRoof.control (hp : 0 < ε) (floor : ∀ y, 2*ε^50 < B y)
    (price : PlaneFlow.Slope B) (gap : Gap W τ x)
    (flat : ∀ i y, |y-x i| ≤ W → B y = τ i)
    (a : ∀ i, RoofSite ε W (τ i) (x i) (w i) (T i) (X i))
    (old : ∀ y z t, 0 ≤ t → t < B y-ε^50/2 → event t y z ∈ A)
    (new : ∀ i y z, |y-X i z| < w i → ∀ t ∈ Ico 0 (T i z), event t y z ∈ A)
    (sub : A ⊆ u.dom) (impact : ∀ i z, event (T i z) (X i z) z ∉ u.dom) :
    let R := commonRoof B τ ε w T X
    Admissible R ∧ under R ⊆ A ∧ face R ∩ frontier u.dom = contacts T X ∧
      face R \ u.dom = contacts T X ∧
      (∀ i y, R (X i y) y = T i y) ∧ face R \ contacts T X ⊆ A := by
  intro R
  have adm := commonRoof.admissible hp floor price a
  have eq : times τ (ε^50) (span τ ε T) = T := by
    funext i z
    simp only [times,span,add_sub_cancel]
  have inside (i) (y : ℝ) (z : Angles) (h : |y-X i z| < w i) := flat i y ((a i).near h)
  have join := band_face (pow_pos hp 50) adm (fun i z => ((a i).duration hp z).1)
    (fun i => (a i).price.1) inside (separated_sites gap a) old
    (by rw [eq]; exact new) sub (by rw [eq]; exact impact)
  rw [eq] at join
  exact ⟨adm,join⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.commonRoof.admissible
#print axioms MHDFourCusp.MHD.General.Comparison.commonRoof.control
