import MHDFourCusp.GeneralCapPencil
import MHDFourCusp.GeneralPencilOff
import MHDFourCusp.FirstLimitAngles

/-!
# Uniform physical prices for the approaching graphs at a fixed positive separation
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

def stateRoom (ρ : ℝ) := min (ρ/2/2) (1/16)

def WordBounds (d : Development (Cauchy.problem S g₀)) (β ρ H : ℝ) (z : Point) :=
  z ∈ d.dom ∧ ContDiffAt ℝ ∞ d.sol z ∧ dist (d.sol z) (background β) < stateRoom ρ ∧
    ∀ α : PressureWord.Word, α.length ≤ 12 → ‖PressureWord.jet α d.sol z‖ ≤ H

def OffEstimates (u : ∀ j, Development (Cauchy.problem S (g₁ j))) (β ρ t₀ r : ℝ)
    (A Y : ℕ → Angles → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ j z t x, t₀ < t → t < A j z →
    δ ≤ (A j z-t)+|x-Y j z| → |x-Y j z| < r → WordBounds (u j) β ρ H (event t x z)

def OffReady (i : Family) (b : PencilBounds) (ρ ε : ℝ) : Prop :=
  ∀ {S : Set State} {g₁ : ℕ → Cauchy.Datum} {u : ∀ j, Development (Cauchy.problem S (g₁ j))}
    {e : Eigen} {β τ₀ X D₀ : ℝ} {m : ℕ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point},
    (∀ j, MeasuredPencil (u j) i b e β ε τ₀ X m D₀ (S₁ j) (Y₁ j)) →
    S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
    OffEstimates u β ρ (τ₀-ε^50) (coreWidth i b.k b.w.Δ*ε^6) (readings τ₀ ε S₁) (longitudes Y₁)

theorem off_ready (i : Family) (b : PencilBounds) (hr : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), OffReady i b ρ ε := by
  have pos : 0 < stateRoom ρ := lt_min (half_pos (half_pos hr)) (by norm_num)
  have inc : stateRoom ρ < ρ := (min_le_left _ _).trans_lt (by linarith only [hr])
  filter_upwards [b.w.off_words_at i b.curve b.M (half_pos pos) b.radius b.cost] with ε pay
  intro S g₁ u e β τ₀ X D₀ m S₁ Y₁ p press wide δ hd
  obtain ⟨H,hH,words⟩ := pay δ hd (background β)
    ((Metric.closedBall_subset_ball ((half_lt_self pos).trans inc)).trans (wide.trans press))
  refine ⟨H,hH,?_⟩
  intro j z t x ht before sep near
  let h := (p j).lift press
  obtain ⟨mem,sm,small,jet⟩ := words h.pencil h.positive h.width h.left h.right h.bottom h.top
    h.branch h.src h.row h.entry h.close z t x ht before sep near
  exact ⟨mem,sm,(Metric.mem_closedBall.mp small).trans_lt (half_lt_self pos),jet⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.off_ready
