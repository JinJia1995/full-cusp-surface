import MHDFourCusp.RecoveryBounds
import MHDFourCusp.PressureGeometry

/-!
# The commuted normal equation in a pressure chart

The row at β recovers the label derivative of order |β| + 1.
All highest state derivatives on the right are tangential and carry J.
The geometry derivatives are transverse. The only other input is the
ordinary commuted source of order |β| from the pressure system.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Dir Col)
open Top (c)
open scoped ContDiff

def derivatives (q : Chart) (β : Word) (x : Point) (j : Dir) : Col :=
  field q (index j :: β) x

def normal (q : Chart) (β : Word) (x : Point) : H :=
  (jet (normalIndex :: β) (state q) x).2.2

def lower (q : Chart) (β : Word) (x : Point) : H :=
  ((source q β x).v,(source q β x).compat)

def normalSq (q : Chart) (β : Word) (x : Point) := ‖normal q β x‖^2
def lowerSq (q : Chart) (β : Word) (x : Point) := ‖lower q β x‖^2

variable {q : Chart} {x : Point}

/-- The commuted raw equations, with ordinary derivative words in all
four directions. Smoothness is needed only at the evaluation point. -/
theorem raw (h : Smooth q x) (β : Word) :
    Column.Raw (c q x) (derivatives q β x) (source q β x) := by
  have he : PressureEnergy.Graph.diff (field q β) x = derivatives q β x := by
    funext j
    rw [h.diff, derivatives, field, jet_cons, commute h.packed]
    rfl
  have hr := h.raw β
  rw [he] at hr
  exact hr

/-- Solving the row after commuting gives a direct substitute for
differentiating the inverse in the recovery formula. -/
theorem formula (h : Smooth q x) (gap : Normal.Gap (c q x)) (β : Word) :
    normal q β x = solve (c q x)
      (q.J x • tangent (derivatives q β x), geometry (derivatives q β x), lower q β x) :=
  recovered gap (raw h β) (fun i => (h.valid.slope i).1)
    (h.gauge_V (none :: β)) (h.gauge_V (normalIndex :: β))

/-- The range is fixed using only the state, the first derivatives of
the graph, and the residual state. The upper bound on J is used later. -/
structure Bounds (e : Eigen) (u : State) (r R δ B M L C : ℝ) (K : Set Q) : Prop where
  in_domain : ∀ {q : Chart} {x : Point}, dist (q.args x) (u,0) ≤ r →
    ‖state q x‖ ≤ R → state q x ∈ K
  compact : IsCompact K
  positive : 0 < δ
  bound : 0 < B
  derivative : 0 < C
  test : StripNorm.UniformTest (symbols e) Top.form K M L
  solve_bound : ∀ z ∈ K,
    |((symbols e).coeff z).J * ((symbols e).coeff z).σ| ≤ δ →
    Nonempty (Normal.Gap ((symbols e).coeff z)) ∧ ‖solve ((symbols e).coeff z)‖ ≤ B
  op_bound : ∀ z ∈ K, ‖fderiv ℝ (operator e) z‖ ≤ C

variable {e : Eigen} {i : Family} {u : State} {r R δ B M L C d : ℝ}

/-- Fix the constants before choosing a solution or a derivative word.
The same construction applies to all four magnetosonic branches. -/
theorem uniform (h : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0:ℝ), ∀ R, ∃ δ B M L C K, Bounds e u r R δ B M L C K := by
  obtain ⟨r,hr,pack⟩ := Top.compact h hu
  refine ⟨r,hr,?_⟩
  intro R
  obtain ⟨K,W,reg,_,incl,M,L,test⟩ := pack R
  obtain ⟨δ,hδ,B,hB,inv⟩ := uniform_solve reg
  have hc : ContinuousOn (fderiv ℝ (operator e)) K := fun z hz =>
    ((op_smooth (test.regular z hz)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := reg.compact.exists_bound_of_continuousOn (f := fderiv ℝ (operator e)) hc
  exact ⟨δ,B,M,L,max C 1,K,incl,reg.compact,hδ,hB,lt_of_lt_of_le zero_lt_one (le_max_right _ _),test,
    inv,fun z hz => (hC z hz).trans (le_max_left _ _)⟩

/-- The two costs distinguish the state and geometry quadratic forms. -/
def stateCost (M L : ℝ) := L * StripNorm.columnCost M
def geoCost (M L : ℝ) := StripNorm.geoCost M * L

private theorem state_density (q : Chart) (x : Point) (α : Word) :
    Top.current q α .t x = q.J x * Coupling.square (Top.A q x)
      ((c q x).Z (field q α x)) (Corrected.B (c q x) (field q α x)) := by
  rw [Top.density]
  rfl

private theorem geometry_density (q : Chart) (x : Point) (α : Word) :
    Geometry.current q α .t x = Coupling.square (Top.A q x)
      (Geometric.Gₐ (c q x) (field q α x)) (Geometric.Gᵢ (c q x) (field q α x)) :=
  Geometry.density q α x

namespace Bounds
variable {K : Set Q} (g : Bounds q.e u r R δ B M L C K)
include g

theorem stateCost_pos : 0 < stateCost M L :=
  lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le g.test.metric (StripNorm.columnCost_one g.test.major))

theorem geoCost_pos : 0 < geoCost M L :=
  lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (StripNorm.geoCost_one g.test.major) g.test.metric)

theorem energies (h : Smooth q x) (hk : state q x ∈ K)
    (hj : q.J x ≤ 1) (α : Word) :
    q.J x * ‖(jet α (state q) x).2.2‖^2 ≤ stateCost M L * Top.current q α .t x ∧
    ‖(jet α (state q) x).2.1‖^2 ≤ geoCost M L * Geometry.current q α .t x := by
  obtain ⟨a,ha,hh⟩ := g.test.estimates
  obtain ⟨he,hl⟩ := hh _ hk h.valid.positive.le hj
  have hf := g.test.form _ hk
  rw [show Top.form (state q x) = Top.A q x from rfl] at hf
  rw [show (symbols q.e).coeff (state q x) = c q x from rfl] at he hl
  rw [state_density, geometry_density]
  exact columns (jet α (state q) x) he hl ha hf h.valid.positive
    h.valid.base.normalized h.valid.base.residual (fun i => (h.valid.slope i).1)
    (h.gauge_V α) (h.gauge_W α)

/-- Normal derivatives at order |β| + 1 are controlled by the tangential
state energy, the two transverse geometry energies and the source at β.
No reciprocal spacing occurs in this pointwise comparison. -/
theorem estimate (h : Smooth q x) (hk : state q x ∈ K)
    (hj : q.J x ≤ 1) (hs : |q.J x * (c q x).σ| ≤ δ) (β : Word) :
    normalSq q β x ≤ B^2 *
      (stateCost M L * (Top.current q (none :: β) .t x +
        ∑ i, Top.current q (sideIndex i :: β) .t x) +
       geoCost M L * (∑ i, Geometry.current q (sideIndex i :: β) .t x) +
       lowerSq q β x) := by
  obtain ⟨⟨gap⟩,hb⟩ := g.solve_bound _ hk hs
  have he := g.energies h hk hj
  have hr := square gap (raw h β) (fun i => (h.valid.slope i).1)
    (h.gauge_V (none :: β)) (h.gauge_V (normalIndex :: β)) h.valid.positive.le hj hb
  rw [mul_add (stateCost M L), Finset.mul_sum, Finset.mul_sum]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (he (none :: β)).1
      (Finset.sum_le_sum fun i _ => (he (sideIndex i :: β)).1))
      (Finset.sum_le_sum fun i _ => (he (sideIndex i :: β)).2)) le_rfl) (sq_nonneg _))

end Bounds

end MHDFourCusp.MHD.PressureWord.Recovery
end
