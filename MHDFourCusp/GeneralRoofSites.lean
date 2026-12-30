import MHDFourCusp.GeneralRoofSlope
import MHDFourCusp.GeneralPlaneGap

/-!
# Local conditions for fitting the four lifts together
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

structure RoofSite (ε W τ x w : ℝ) (T X : Angles → ℝ) : Prop where
  price : LiftReady w ε
  fit : w+ε^24 ≤ W
  time : ContDiff ℝ 10 T
  place : ContDiff ℝ 10 X
  periodic : TorusPeriodic T
  turn : ∀ j z, X (Terminal.turn j z) = X z
  bounds : ∀ z, T z ∈ Icc (τ-ε^50+ε^50/2) (τ-ε^50+2*ε^50)
  close : ∀ z, |X z-x| ≤ ε^24
  small : ∀ z, ‖iteratedFDeriv ℝ 1 (fun y => T y-τ) z‖ ≤ ε^16 ∧
    ‖iteratedFDeriv ℝ 1 (fun y => X y-x) z‖ ≤ ε^16

theorem RoofSite.duration {τ x w : ℝ} {T X : Angles → ℝ}
    (a : RoofSite ε W τ x w T X) (hp : 0 < ε) (z : Angles) :
    0 < T z-(τ-ε^50) ∧ T z-(τ-ε^50) ≤ 2*ε^50 := by
  constructor <;> linarith only [pow_pos hp 50,(a.bounds z).1,(a.bounds z).2]

theorem RoofSite.slope {τ x w : ℝ} {T X : Angles → ℝ}
    (a : RoofSite ε W τ x w T X) (hp : 0 < ε) :
    ∀ p q, top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) w (fun y => T y-(τ-ε^50)) X) p -
      top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) w (fun y => T y-(τ-ε^50)) X) q ≤
        1/64 * dist p q := by
  refine a.price.2 (a.time.sub contDiff_const) a.place (a.duration hp) ?_
  intro z
  have fee (f : Angles → ℝ) (b : ℝ) :
      ‖iteratedFDeriv ℝ 1 (fun y => f y-b) z‖ = ‖fderiv ℝ f z‖ := by
    rw [show 1 = 0+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,
      fderiv_sub_const]
  have pair := a.small z
  rw [fee,fee] at pair
  rw [fderiv_sub_const]
  exact pair

theorem RoofSite.near {τ x w : ℝ} {T X : Angles → ℝ}
    (a : RoofSite ε W τ x w T X) {y : ℝ} {z : Angles} (h : |y-X z| < w) : |y-x| ≤ W :=
  (abs_sub_le _ (X z) _).trans ((add_le_add h.le (a.close z)).trans a.fit)

theorem separated_sites (gap : Gap W τ x)
    (a : ∀ i, RoofSite ε W (τ i) (x i) (w i) (T i) (X i)) : DisjointBands w X := by
  intro i j y z hi hj
  by_contra ne
  have bound := abs_sub_le (x i) y (x j)
  rw [abs_sub_comm (x i) y] at bound
  have pos : 0 < W := (add_pos_of_pos_of_nonneg (a i).price.1
    (by positivity : 0 ≤ ε^24)).trans_le (a i).fit
  linarith only [(a i).near hi,(a j).near hj,bound,pos,gap.pair i j ne,abs_nonneg (τ i-τ j)]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.RoofSite.duration
#print axioms MHDFourCusp.MHD.General.Comparison.RoofSite.slope
#print axioms MHDFourCusp.MHD.General.Comparison.RoofSite.near
#print axioms MHDFourCusp.MHD.General.Comparison.separated_sites
