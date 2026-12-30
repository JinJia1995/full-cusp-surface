import MHDFourCusp.GeneralEntranceUpgrade

/-!
# Four pressure charts in a single physical development
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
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
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}
variable {a : Family → ℝ} {d₀ : Family → Localization.Profile}
  {W₀ : PlaneRays.Profile} {i : Family} {z : Point}

variable {w σ J L₀ : ℝ} {Z : Family → State} {m₀ : ℕ}


/-- The constants and all four signed rows are picked independently of
the perturbation and the particular sequence approximating it. -/
structure Gate (d : PlaneBounds) (β ε w r σ B J : ℝ) (t a x : Family → ℝ)
    (d₀ : Family → Localization.Profile) (R : ℝ → ℝ) (U : PlaneRays.Profile)
    (Z : Family → State) (m k q : ℕ) : Prop where
  inlet : ∀ i, Inlet d i β ε w r B J (t i) (a i) (x i) (d₀ i) R U (Z i) m
  width : σ ∈ Ioo 0 (pressureWidth J r)
  short : r ≤ 1
  accurate : Accurate B J ε σ q
  second : 2 ≤ k

def FourAccess (d : PlaneBounds) (β ε w r σ B J : ℝ) (t a x : Family → ℝ)
    (d₀ : Family → Localization.Profile) (R : ℝ → ℝ) (U : PlaneRays.Profile)
    (Z : Family → State) (m k q : ℕ)
    {g : Cauchy.Datum} (v : Development (Cauchy.problem S g)) : Prop :=
  ∀ i, Access d i β ε w r σ B J (t i) (a i) (x i) (d₀ i) R U (Z i) v m k q

theorem Gate.access (h : Gate d β ε w r σ B J t a x d₀ R U Z m₀ k q)
    (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (ref : General.Reference N n β φ ε L₀ L d t G T W₀)
    {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    (phys : Slab.Physical v) (live : lowerDomain G ε ⊆ v.dom)
    (sm : ∀ z ∈ lowerDomain G ε, 0 < clock z → ContDiffAt ℝ k v.sol z)
    (close : MixedClose k q ε G W₀ v.sol) :
    FourAccess d β ε w r σ B J t a x d₀ R U Z m₀ k q v := by
  have near := near_faces plane ref close sm
  intro j
  exact ⟨⟨h.inlet j,by have := h.second; omega,near j,h.short,h.width,h.accurate.toLevelCost⟩,
    h.second,h.accurate,phys,fun _ hz => live (cylinder_inside plane hz)⟩

theorem FourAccess.charts {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    (h : FourAccess d β ε w r σ B J t a x d₀ R U Z m₀ k q v)
    {E : Family → PressureRows.Eigen}
    (he : ∀ i, (E i).ℓ = Pressure.row (ε*gauge i β)) :
    ∀ i, PhysicalChart v
      (sectionChart i β ε (a i) r σ (d₀ i) U (Z i) v.sol (E i))
      ε r σ (t i) d.W (x i) (trueCost B J) (Z i) k :=
  fun i => (h i).chart (he i)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Gate.access
#print axioms MHDFourCusp.MHD.General.Comparison.FourAccess.charts
