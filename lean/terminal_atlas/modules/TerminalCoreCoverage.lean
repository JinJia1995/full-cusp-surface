import TerminalLocalExclusion

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

/-- The perturbed chart covers a fixed interval on each transverse fiber.
Only position control at the two endpoints is needed. -/
theorem fibers_cover_core {Z : Type*} {r p d : ℝ} (hr : 0 < r)
    {reference : ℝ → ℝ} (phi : ℝ → Z → ℝ)
    (hleft : reference (-r/4) ≤ p-3*d) (hright : p+3*d ≤ reference (r/4))
    (hclose : ∀ z a, a ∈ Icc (-r/4) (r/4) → |phi a z - reference a| ≤ d/2)
    (hcont : ∀ z, ContinuousOn (fun a => phi a z) (Icc (-r/4) (r/4)))
    (x : ℝ) (z : Z) (hx : |x-p| ≤ 5*d/2) :
    ∃ a ∈ Icc (-r/4) (r/4), phi a z = x := by
  have hlr : -r/4 ≤ r/4 := by linarith
  have h₁ := abs_le.mp (hclose z _ (left_mem_Icc.mpr hlr))
  have h₂ := abs_le.mp (hclose z _ (right_mem_Icc.mpr hlr))
  have hb := abs_le.mp hx
  have target : x ∈ Icc (phi (-r/4) z) (phi (r/4) z) := by
    constructor <;> linarith only [h₁.2,h₂.1,hb.1,hb.2,hleft,hright]
  exact intermediate_value_Icc hlr (hcont z) target

/-- A compact-limit chart preserves coverage: the longitudinal comparison
hypothesis is closed, and is needed only at the two endpoints. -/
theorem closed_fiber_endpoint_bounds {Z : Type*} {r p d : ℝ} {t : ℝ}
    {phi : ℕ → ℝ → Z → ℝ} {Phi : ℝ → Z → ℝ} {ref : ℝ → ℝ → ℝ}
    (lim : ∀ a z, Filter.Tendsto (fun i => phi i a z) Filter.atTop
      (nhds (Phi a z)))
    (estimate : ∀ z a, ∀ᶠ i in Filter.atTop,
        |phi i a z - ref t a| ≤ d/2)
    (sep₁ : ref t (-r/4) ≤ p-3*d) (sep₂ : p+3*d ≤ ref t (r/4)) :
    ∀ z, Phi (-r/4) z ≤ p-5*d/2 ∧ p+5*d/2 ≤ Phi (r/4) z := by
  intro z
  have close (a : ℝ) : |Phi a z - ref t a| ≤ d/2 :=
    le_of_tendsto ((lim a z).sub_const (ref t a)).abs (estimate z a)
  have h₁ := (abs_le.mp (close (-r/4))).2
  have h₂ := (abs_le.mp (close (r/4))).1
  constructor <;> linarith only [h₁,h₂,sep₁,sep₂]

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.fibers_cover_core
#print axioms Cusp.TerminalUpgrade.closed_fiber_endpoint_bounds

namespace Cusp.TerminalUpgrade
open Set

/-- The covered core and the exterior estimate overlap. This turns the
estimate outside the core into the only off-chart bound needed by the
compactness argument. -/
theorem off_chart_bound_of_core_exterior
    {A X : Type*} {P : ℝ → A → X} {clock longitudinal g : X → ℝ}
    {t₀ T p d B : ℝ} (hd : 0 < d)
    (core : ∀ x, clock x ∈ Ioo t₀ T → |longitudinal x-p| ≤ 5*d/2 →
      x ∈ range (P (clock x)))
    (bound : ∀ x, clock x ∈ Ioo t₀ T → 2*d < |longitudinal x-p| → g x ≤ B)
    (x : X) (ht : clock x ∈ Ioo t₀ T) (off : x ∉ range (P (clock x))) :
    g x ≤ B := by
  have far : 5*d/2 < |longitudinal x-p| := lt_of_not_ge (fun h => off (core x ht h))
  exact bound x ht (by linarith only [far,hd])

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.off_chart_bound_of_core_exterior
