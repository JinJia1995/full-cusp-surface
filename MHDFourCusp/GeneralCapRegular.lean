import MHDFourCusp.GeneralCapUniform
import MHDFourCusp.FormationGeometry

/-!
# Quantitative regularity of both limiting contact coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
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

open CartesianEnergy.Sobolev (normTen)
open CartesianEnergy.FiniteLimit (shifted_limit)
open MHDFourCusp.Terminal.EntranceCell (sum_comparison)


structure Located (ε τ x : ℝ) (T Z : Angles → ℝ) : Prop where
  smooth : ContDiff ℝ 10 T
  position : ContDiff ℝ 10 Z
  turn : ∀ j z, Z (Terminal.turn j z) = Z z
  price : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
    ‖iteratedFDeriv ℝ j (fun y => T y-τ) z‖ ≤ ε^16 ∧
    ‖iteratedFDeriv ℝ j (fun y => Z y-x) z‖ ≤ ε^16
  total : normTen (fun y => T y-τ) + normTen (fun y => Z y-x) ≤ ε^2

theorem located :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {τ x : ℝ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point},
      (∀ j, PressureWord.Top.Joint.Fiber.Coordinates ε τ x (S₁ j) (Y₁ j)) →
      Located ε τ x (value (readings τ ε S₁)) (value (longitudes Y₁)) := by
  filter_upwards [sum_comparison] with ε sum
  intro τ x S₁ Y₁ info
  obtain ⟨st,_,bt⟩ := shifted_limit (readings τ ε S₁) (a := τ)
    (C := ε^16) (fun j => (info j).time)
    (fun j z n hn => ((info j).measured z n hn).1)
  obtain ⟨sp,_,bp⟩ := shifted_limit (longitudes Y₁) (a := x)
    (C := ε^16) (fun j => (info j).place)
    (fun j z n hn => ((info j).measured z n hn).2)
  have fees (z n) (hn : n ≤ 10) := And.intro (bt z n hn) (bp z n hn)
  refine ⟨st,sp,?_,fees,sum fees⟩
  intro k z
  exact congrArg (limUnder along) (funext fun j => (info j).periodic k z)

theorem Located.close (h : Located ε τ₀ X T₁ Z₁) (z : Angles) :
    |T₁ z-τ₀| ≤ ε^16 ∧ |Z₁ z-X| ≤ ε^16 := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h.price z 0 (by decide)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.located
#print axioms MHDFourCusp.MHD.General.Comparison.Located.close
