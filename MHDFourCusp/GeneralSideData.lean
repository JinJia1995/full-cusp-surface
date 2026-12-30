import MHDFourCusp.GeneralEntranceOrders
import MHDFourCusp.GeneralEntranceBall

/-!
# Both orders on the same physical approximation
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
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}
variable {a : Family → ℝ} {d₀ : Family → Localization.Profile}
  {W₀ : PlaneRays.Profile} {i : Family} {z : Point}

variable {w σ J : ℝ} {Z : Family → State} {m₀ : ℕ}
open General.Entry.Sample (anchor anchor_attached)
variable {B₁ J₁ w₁ : ℝ} {k₀ : ℕ}

def Sampled (d : PlaneBounds) (i : Family) (B J : ℝ) (m₀ k n : ℕ) (B₁ J₁ w₁ : ℝ)
    (β ε σ t x : ℝ) {g : Cauchy.Datum} (u : Development (Cauchy.problem S g)) : Prop :=
  ∃ y : General.Entry.Sample d i B J m₀ k n, y.ε = ε ∧ y.b = β ∧ y.ρ = σ ∧ y.t = t ∧ y.x = x ∧
    y.Order B₁ J₁ w₁ 13 14 717 ∧ y.Attached u

theorem FourAccess.sampled (low : Gate d β ε w₁ r σ B₁ J₁ t a x d₀ R U Z 13 14 717)
    (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    {ξ : Space → State} {u : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
    (arr : Arrival N (mixedExponent N q) ε F p β φ ξ (ρ/2) G W₀ u)
    (h : FourAccess d β ε w r σ B J t a x d₀ R U Z m₀ (N-4) q u)
    (hk : 14 ≤ k₀) (hs : k₀+4 ≤ N) (hq : 717 ≤ q) (i : Family) :
    Sampled d i B J m₀ k₀ q B₁ J₁ w₁ β ε σ (t i) (x i) u := by
  have sm : ∀ y ∈ Cylinder d.W ε (t i) (x i), ContDiffAt ℝ ∞ u.sol y :=
    fun y hy => arr.smooth y (cylinder_inside plane hy) hy.1
  let z := anchor (h i) sm
  have ord : z.Order B J w m₀ k₀ q :=
    ⟨z.ready.inlet,z.ready.width.2,z.accurate,by omega,by omega,le_rfl⟩
  exact ⟨z.reduce ord,rfl,rfl,rfl,rfl,rfl,
    ⟨low.inlet i,low.width.2,low.accurate,by decide,hk,hq⟩,
    (anchor_attached (h i) sm).reduce ord⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.FourAccess.sampled
