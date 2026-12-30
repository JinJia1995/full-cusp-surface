import MHDFourCusp.GeneralCapRoof
import MHDFourCusp.GeneralPencilCoreWords
import MHDFourCusp.GeneralPencilMeasured

/-!
# Actual clocks and columns for a family of physical pencils
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph impact_at_angle)
open CartesianEnergy.FiniteLimit (cap_small cap_admissible cap_room cap_center cap clock_limit chosen)
variable {t₀ X w κ a₀ b₀ W₁ : ℝ} {q₀ : Chart} {S₀ : Angles → ℝ} {Y₀ : Angles → Point}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point}
variable {A₁ X₁ : ℕ → Angles → ℝ} {T₁ Z₁ : Angles → ℝ}
open PressureRows (Eigen)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth coreWidth_pos)
variable {a₀' : PencilBounds} {i : Family} {e : Eigen} {D₀ τ₀ : ℝ} {m₀ : ℕ}


def readings (τ₀ ε : ℝ) (S₁ : ℕ → Angles → ℝ) :=
  fun j z => τ₀-ε^50+S₁ j z

def longitudes (Y₁ : ℕ → Angles → Point) :=
  fun j z => PressureRows.label (Y₁ j z)

theorem CapBase.moving (a : CapBase u β ε ρ G v)
    (p : ∀ j, MeasuredPencil (u j) i a₀' e β ε τ₀ X m₀ D₀ (S₁ j) (Y₁ j))
    (flat : ∀ y, |y-X| ≤ W₁*ε^6 → G y = τ₀) (room : ε^24 ≤ W₁*ε^6)
    (short : ε^50 ≤ 1/2) :
    MovingGeometry (τ₀-ε^50) ε X (readings τ₀ ε S₁) (longitudes Y₁) := by
  have ok (j : ℕ) := impact_within (d := u j) (T := G)
    (fun z hz => (a.early z hz).1 j) (p j).positive room
    (fun y hy => (flat y hy).trans (sub_add_cancel _ _).symm)
    (p j).angles.position (p j).pencil.positive (p j).pencil.small short
    (p j).start (p j).cap (p j).graph
  exact ⟨fun j => (ok j).1,fun j => (ok j).2.1,fun j => (ok j).2.2,fun j => (p j).angles.position⟩

def CoreReady (i : Family) (b : PencilBounds) (ρ ε : ℝ) : Prop :=
  ∀ {S : Set State} {g₁ : ℕ → Cauchy.Datum} {u : ∀ j, Development (Cauchy.problem S (g₁ j))}
    {e : Eigen} {β τ₀ X D₀ : ℝ} {m₀ : ℕ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point},
    (∀ j, MeasuredPencil (u j) i b e β ε τ₀ X m₀ D₀ (S₁ j) (Y₁ j)) →
    S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
    CoreEstimates u β ρ (τ₀-ε^50) (coreWidth i b.k b.w.Δ*ε^6) (readings τ₀ ε S₁) (longitudes Y₁)

theorem core_ready (i : Family) (b : PencilBounds) (hr : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), CoreReady i b ρ ε := by
  filter_upwards [b.w.core_words_at i b.curve b.M (half_pos hr) b.radius b.cost] with ε pay
  intro S g₁ u e β τ₀ X D₀ m₀ S₁ Y₁ p press wide δ hd
  obtain ⟨H,hH,words⟩ := pay δ hd (background β)
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans (wide.trans press))
  refine ⟨H,hH,?_⟩
  intro j z t x ht gap near
  let h := (p j).lift press
  exact words h.pencil h.positive h.width h.left h.right h.bottom h.top h.branch h.src h.row
    h.entry h.close z t x ht gap near

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CapBase.moving
#print axioms MHDFourCusp.MHD.General.Comparison.core_ready
