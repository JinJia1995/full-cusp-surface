import MHDFourCusp.GeneralRoofExact
import MHDFourCusp.TiltedRestart27WeakRoof

/-!
# A uniform slope price for each individual lift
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

def LiftReady (w ε : ℝ) : Prop :=
  0 < w ∧ ∀ {S X : Angles → ℝ},
    ContDiff ℝ 10 S → ContDiff ℝ 10 X →
    (∀ z, 0 < S z ∧ S z ≤ 2*ε^50) →
    (∀ z, ‖fderiv ℝ S z‖ ≤ ε^16 ∧ ‖fderiv ℝ X z‖ ≤ ε^16) →
    ∀ p q, top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) w S X) p -
      top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) w S X) q ≤ 1/64*dist p q

theorem lift_ready (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, LiftReady (W*ε^6) ε := by
  filter_upwards [self_mem_nhdsWithin,weak_lift hW] with ε he slope
  exact ⟨mul_pos hW (pow_pos (show 0 < ε from he) 6),slope⟩

theorem periodic_turn {f : Angles → ℝ} (h : TorusPeriodic f) (j : Fin 2) (z : Angles) :
    f (Terminal.turn j z) = f z := by
  have eq : (Pi.single j (2*Real.pi) : Angles) =
      (2*Real.pi) • (Pi.single j 1 : Angles) := by
    funext k
    by_cases h' : k = j <;> simp [Pi.single_apply,h']
  have per := h j z
  rw [eq] at per
  exact per

def span (τ : Family → ℝ) (ε : ℝ) (T : SurfaceData) : SurfaceData :=
  fun i z => T i z-(τ i-ε^50)

def commonRoof (B : ℝ → ℝ) (τ : Family → ℝ) (ε : ℝ) (w : Family → ℝ)
    (T X : SurfaceData) : Height :=
  MHDFourCusp.Cauchy.CuspRoof.roof B (ε^50) w (span τ ε T) X

theorem commonRoof.smooth {n : ℕ} (sB : ContDiff ℝ n B) (sT : ∀ i, ContDiff ℝ n (T i))
    (sX : ∀ i, ContDiff ℝ n (X i)) :
    ContDiff ℝ n (fun z : ℝ × Angles => commonRoof B τ ε w T X z.1 z.2) :=
  MHDFourCusp.Cauchy.CuspRoof.smooth sB
    (fun i => (sT i).sub contDiff_const) sX

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.lift_ready
#print axioms MHDFourCusp.MHD.General.Comparison.periodic_turn
#print axioms MHDFourCusp.MHD.General.Comparison.commonRoof.smooth
