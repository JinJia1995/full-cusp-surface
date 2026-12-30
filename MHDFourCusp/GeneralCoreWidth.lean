import MHDFourCusp.GeneralCoreCoordinates
import MHDFourCusp.GeneralCoreLater

/-!
# The inner disks contain the full complement of the exterior comparison region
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

structure NearReady (i : Family) (b : PencilBounds) (ρ W₁ ε : ℝ) : Prop where
  off : OffReady i b ρ ε
  small : ε ∈ Ioc (0:ℝ) 1
  cover : 2*ε^7 ≤ coreWidth i b.k b.w.Δ*ε^6/4
  tiny : ε^24 ≤ coreWidth i b.k b.w.Δ*ε^6/4
  width : coreWidth i b.k b.w.Δ*ε^6 ≤ W₁

theorem near_ready (i : Family) (b : PencilBounds) (hρ : 0 < ρ) (hw : 0 < W₁) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), NearReady i b ρ W₁ ε := by
  have pos := coreWidth_pos i b.curve b.w.hΔ
  have fee : ∀ᶠ ε in 𝓝 (0:ℝ), 2*ε < coreWidth i b.k b.w.Δ/4 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using div_pos pos (show (0:ℝ)<4 by norm_num))
  filter_upwards [off_ready i b hρ,column_ready i b hρ hw,fee.filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT zero_lt_one] with ε ok sizes price he
  have inc : 2*ε^7 ≤ coreWidth i b.k b.w.Δ*ε^6/4 := by
    linarith only [mul_lt_mul_of_pos_right price (pow_pos he.1 6)]
  exact ⟨ok,he,inc,(pow_le_pow_of_le_one he.1.le he.2 (by decide : 7 ≤ 24)).trans
    (by linarith only [inc,pow_pos he.1 7]),sizes.width⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.near_ready
