import MHDFourCusp.GeneralCapFamily
import MHDFourCusp.GeneralPlaneTheorem

/-!
# The spacelike boundary, pressure pole and location estimates
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional
open CartesianEnergy FullBoundary
open FullCover (Angles)
open FullAtlas (event)
open MHDFourCusp.Cauchy (SurfaceData Admissible Height TorusPeriodic under face contacts)
open PressureRows (db)
open CartesianEnergy.Sobolev (normTen)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ : ℝ}
    {τ x : Family → ℝ} {T X : SurfaceData} {R : Height} {i : Family}

/-- A pressure pole at the limiting, fixed impact coordinate. -/
def Compression (v : Development (Cauchy.problem S g)) (β ε : ℝ) (i : Family)
    (T X : Angles → ℝ) : Prop :=
  ∀ z, event (T z) (X z) z ∈ frontier v.dom ∧ event (T z) (X z) z ∉ v.dom ∧
    Tendsto (fun t => Pressure.row (ε*gauge i β)
      (PressureRows.D db v.sol (event t (X z) z))) (𝓝[<] (T z)) atTop ∧
    Tendsto (fun t => ‖PressureRows.D db v.sol (event t (X z) z)‖) (𝓝[<] (T z)) atTop

structure RoofResult (v : Development (Cauchy.problem S g)) (β ε ρ : ℝ)
    (d : PlaneBounds) (d₀ : Family → Localization.Profile) (τ x : Family → ℝ)
    (T X : SurfaceData) (R : Height) : Prop where
  greatest : Greatest v
  domain : v.dom = unionDom (Cauchy.problem S g)
  physical : Slab.Physical v
  top : Admissible R
  smooth : ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2)
  below : under R ⊆ v.dom
  edge : face R ∩ frontier v.dom = contacts T X
  missing : face R \ v.dom = contacts T X
  center : ∀ i z, R (X i z) z = T i z
  regular : ∀ z ∈ under R ∪ (face R \ contacts T X),
    z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background β) (ρ/2) ∧
      (0 < clock z → ContDiffAt ℝ 11 v.sol z)
  time : ∀ i, TorusPeriodic (T i)
  place : ∀ i, TorusPeriodic (X i)
  positive : ∀ i z, 0 < T i z
  separation : ∀ i j, i.index < j.index → ∀ y z,
    2*|T i y-T j z| < X j z-X i y
  pole : ∀ i, Compression v β ε i (T i) (X i)
  location : ∀ i, Located ε (τ i) (x i) (T i) (X i)
  expansion : ∀ i, Expansion (d₀ i) ε d.C (T i) (X i)

theorem RoofResult.precedes (h : RoofResult v β ε ρ d d₀ τ x T X R)
    {j : Family} (before : Compares (d₀ i) (d₀ j) (2*d.C+3) ε) : ∀ y z, T i y < T j z := by
  have costs (i) (y) : |T i y-(d₀ i).time ε| ≤ (2*d.C+3)*ε := by
    have fee := ((h.expansion i).1 y 0 (by decide)).1
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at fee
  exact fun y z => before _ _ (costs i y) (costs j z)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.RoofResult.precedes
