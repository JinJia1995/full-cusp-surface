import MHDFourCusp.GeneralCapPencil

/-!
# Small amplitude choices for the physical column theorem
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


def windowWidth (i : Family) (b : PencilBounds) (ε : ℝ) := coreWidth i b.k b.w.Δ*ε^6/32

structure ColumnReady (i : Family) (b : PencilBounds) (ρ W₁ ε : ℝ) : Prop where
  core : CoreReady i b ρ ε
  pos : 0 < ε
  short : ε^50 ≤ 1/2
  large : 4*ε^50 ≤ windowWidth i b ε
  tiny : 4*ε^24 ≤ windowWidth i b ε
  inside : 16*windowWidth i b ε+ε^24 < coreWidth i b.k b.w.Δ*ε^6
  width : coreWidth i b.k b.w.Δ*ε^6 ≤ W₁

theorem column_ready (i : Family) (b : PencilBounds) (hr : 0 < ρ) (hw : 0 < W₁) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ColumnReady i b ρ W₁ ε := by
  have bound : ∀ᶠ ε in 𝓝 (0:ℝ), coreWidth i b.k b.w.Δ*ε^6 < W₁ :=
    (show ContinuousAt (fun e : ℝ => coreWidth i b.k b.w.Δ*e^6) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hw)
  filter_upwards [core_ready i b hr,cap_small (coreWidth_pos i b.curve b.w.hΔ),
    bound.filter_mono nhdsWithin_le_nhds] with ε ready small fee
  obtain ⟨pos,short,large,tiny,inside⟩ := small
  exact ⟨ready,pos,short,large,tiny,inside,fee.le⟩

theorem ColumnReady.columns (h : ColumnReady i a₀' ρ W₁ ε)
    (a : CapBase u β ε ρ G v) (press : S ⊆ Ω)
    (p : ∀ j, MeasuredPencil (u j) i a₀' e β ε τ₀ X m₀ D₀ (S₁ j) (Y₁ j))
    (base : PlaneFlow.Slope G)
    (adm : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (flat : ∀ y, |y-X| ≤ W₁ → G y = τ₀) :
    Columns u β ρ v (τ₀-ε^50) ε X (windowWidth i a₀' ε) (readings τ₀ ε S₁)
      (longitudes Y₁) (value (readings τ₀ ε S₁)) (value (longitudes Y₁)) := by
  have plateau (y : ℝ) (hy : |y-X| ≤ coreWidth i a₀'.k a₀'.w.Δ*ε^6) := flat y (hy.trans h.width)
  have width : 0 < windowWidth i a₀' ε := (mul_pos (by norm_num : (0:ℝ)<4)
    (pow_pos h.pos 50)).trans_le h.large
  have room : ε^24 ≤ coreWidth i a₀'.k a₀'.w.Δ*ε^6 := by linarith only [width,h.inside]
  have low : PlaneFlow.Slope (lowered G (ε^50/2)) := by
    intro x y
    change (G x-ε^50/2)-(G y-ε^50/2) ≤ _
    rw [sub_sub_sub_cancel_right]
    exact base x y
  exact a.columns (a.moving p plateau room h.short) (h.core p press a.wide) low adm
    (fun y hy => (plateau y hy).trans (sub_add_cancel _ _).symm)
    h.pos width h.large h.tiny h.inside

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.column_ready
#print axioms MHDFourCusp.MHD.General.Comparison.ColumnReady.columns
