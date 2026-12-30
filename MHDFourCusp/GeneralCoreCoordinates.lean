import MHDFourCusp.GeneralCoreDisks
import MHDFourCusp.GeneralCapSurface
import MHDFourCusp.TiltedContactSlope

/-!
# The same measured pencils give the two physical Lipschitz bounds
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Problem Development Greatest)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (Budget PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open CartesianEnergy.FiniteLimit (along)
open Cartesian (time spaceProj)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Eigen label)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open scoped ContDiff
variable {β ε ρ X τ₀ t₀ r t W₁ D₀ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {G : ℝ → ℝ} {i : Family} {e : Eigen} {b : PencilBounds} {m : ℕ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {A Y : ℕ → Angles → ℝ} {T Z : Angles → ℝ}

theorem coordinates_lipschitz (he : ε ∈ Ioc (0:ℝ) 1)
    (p : ∀ j, MeasuredPencil (u j) i b e β ε τ₀ X m D₀ (S₁ j) (Y₁ j)) :
    (∀ j y z, |readings τ₀ ε S₁ j y-readings τ₀ ε S₁ j z| ≤ ‖y-z‖) ∧
    (∀ j y z, |longitudes Y₁ j y-longitudes Y₁ j z| ≤ ‖y-z‖) := by
  have lip (f : Angles → ℝ) (b : ℝ) (smooth : ContDiff ℝ 11 f)
      (bound : ∀ z, ‖iteratedFDeriv ℝ 1 (fun y => f y-b) z‖ ≤ ε^16)
      (y z : Angles) : |f y-f z| ≤ ‖y-z‖ := by
    have cost (v) : ‖fderiv ℝ f v‖ ≤ 1 := by
      have h := bound v
      rw [show 1 = 0+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,
        fderiv_sub_const] at h
      exact h.trans (pow_le_one₀ he.1.le he.2)
    simpa only [one_mul] using MHDFourCusp.Cauchy.CuspRoof.price_of_deriv
      (smooth.of_le (by decide)) cost y z
  exact ⟨fun j => lip _ τ₀ (p j).angles.time (fun z => ((p j).angles.measured z 1 (by decide)).1),
    fun j => lip _ X (p j).angles.place (fun z => ((p j).angles.measured z 1 (by decide)).2)⟩

theorem OffReady.disks (ok : OffReady i b ρ ε) (he : ε ∈ Ioc (0:ℝ) 1)
    (tiny : ε^24 ≤ coreWidth i b.k b.w.Δ*ε^6/4)
    (p : ∀ j, MeasuredPencil (u j) i b e β ε τ₀ X m D₀ (S₁ j) (Y₁ j))
    (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S)
    (surf : SurfaceAt u β ε ρ W₁ v i b e τ₀ X S₁ Y₁ T Z)
    (first : ∀ y, t ≤ T y) :
    IncomingDisks u β ρ (τ₀-ε^50) X t (coreWidth i b.k b.w.Δ*ε^6) T Z := by
  obtain ⟨tm,pos⟩ := coordinates_lipschitz he p
  exact off_disks (ok p press wide) (mul_pos (coreWidth_pos i b.curve b.w.hΔ) (pow_pos he.1 _))
    first (fun y => (surf.columns.place y).trans tiny) tm pos surf.columns.clocks surf.columns.places

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.coordinates_lipschitz
#print axioms MHDFourCusp.MHD.General.Comparison.OffReady.disks
