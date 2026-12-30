import MHDFourCusp.PressureCollarFlux

/-!
# The three normal fluxes of a pressure chart

A positive lower bound is needed only for the corrected columns of
the highest order. The constant is chosen on the compact state range
before the derivative word, the solution, or the time is chosen.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph)
open StripNorm (UniformTest topWords lowPower)
open scoped ContDiff
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν j P B : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
variable {e : PressureRows.Eigen}

def CollarRange (e : PressureRows.Eigen) (K : Set Q) (j P : ℝ) : Prop :=
  ∀ {q : Chart} {x : Point}, q.e = e → Smooth q x → state q x ∈ K → j ≤ q.J x →
    ∀ (cut : ℝ → ℝ) (ν : ℝ), |(graph q cut ν).fields.m x| ≤ 1/2 → ∀ α : Word,
      |Geometry.current q α .a x| ≤ P * ‖jet α (state q) x‖^2 ∧
      |(graph q cut ν).current (field q α) .a x| ≤ P * ‖jet α (state q) x‖^2 ∧
      |Top.current q α .a x| ≤ P * ‖jet α (state q) x‖^2

set_option maxRecDepth 2048 in
private theorem top_pair (q : Chart) (α : Word) (x : Point) :
    Top.current q α .a x + Geometry.current q α .a x =
      StripNorm.collarPair ((symbols q.e).coeff (state q x)) (Top.form (state q x))
        (jet α (state q) x) := by
  have hc : (symbols q.e).coeff (state q x) = Top.c q x := rfl
  have ha : Top.form (state q x) = Top.A q x := rfl
  rw [hc,ha]
  rfl

private theorem geometry_pair (q : Chart) (α : Word) (x : Point) :
    Geometry.current q α .a x =
      geometryPair ((symbols q.e).coeff (state q x)) (Top.form (state q x))
        (jet α (state q) x) := by
  have hc : (symbols q.e).coeff (state q x) = Top.c q x := rfl
  have ha : Top.form (state q x) = Top.A q x := rfl
  rw [hc,ha]
  rfl

set_option maxRecDepth 2048 in
theorem lower_pair (h : Smooth q x) (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :
    (graph q cut ν).current (field q α) .a x =
      StripNorm.lowerPair ((symbols q.e).coeff (state q x)) (Top.form (state q x))
        (jet α (state q) x) ((graph q cut ν).fields.m x) .a := by
  have hc : (symbols q.e).coeff (state q x) = Top.c q x := rfl
  have ha : Top.form (state q x) = Top.A q x := rfl
  rw [hc,ha]
  unfold PressureEnergy.Graph.current PressureEnergy.Fields.quadratic
  rw [PressureEnergy.Fields.flux_a _ h.valid.ambient]
  rfl

private theorem peel {a b c d r : ℝ} (h : |a + b| ≤ c * r) (g : |b| ≤ d * r) :
    |a| ≤ (c+d) * r := by
  have hk := abs_sub (a+b) b
  rw [add_sub_cancel_right] at hk
  rw [add_mul]
  exact hk.trans (add_le_add h g)

set_option maxRecDepth 2048 in
theorem collar_uniform (hc : IsCompact K)
    (g : UniformTest (symbols e) Top.form K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) (hj : 0 < j) :
    ∃ P, 0 ≤ P ∧ CollarRange e K j P := by
  obtain ⟨A,ha,hg⟩ := geometry_uniform hc g.regular hs
  obtain ⟨C,hc',hl⟩ := g.lower_collar_pair hc hs (1/2)
  obtain ⟨F,hf,ht⟩ := g.collar_pair hc hs hj
  refine ⟨C + F + A, by positivity,?_⟩
  intro q x he h hk hx cut ν hm α
  subst e
  let w := jet α (state q) x
  have h₁ : |Geometry.current q α .a x| ≤ A * ‖w‖^2 := by
    rw [geometry_pair]
    exact hg _ hk w
  have h₂ : |(graph q cut ν).current (field q α) .a x + Geometry.current q α .a x| ≤
      C * ‖w‖^2 := by
    rw [lower_pair h,geometry_pair]
    exact hl _ hk _ hm w
  have h₃ : |Top.current q α .a x + Geometry.current q α .a x| ≤ F * ‖w‖^2 := by
    rw [top_pair]
    exact ht _ hk hx w
  have hr := sq_nonneg ‖w‖
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hc' hf)) hr),
    (peel h₂ h₁).trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_add_of_nonneg_right hf) le_rfl) hr),
    (peel h₃ h₁).trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_add_of_nonneg_left hc') le_rfl) hr)⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
