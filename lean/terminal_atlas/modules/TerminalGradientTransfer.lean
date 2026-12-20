import PhysicalLimit
import PrefixLimit

namespace Cusp.TerminalUpgrade

open Set Filter
open Cusp.StripNorm Cusp.SimpleWave Cusp.Frame Cusp.Chain Cusp.Strip
open scoped Topology

/-- Transfer the two closed product inequalities at a moving graph point
directly through the original finite-order solution's first-jet limit.
Multiplication by spacing avoids dividing before taking the limit. -/
theorem graph_gradient_product_limit
    {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
    {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
    {ax : Axes e t a y θ l lo up R}
    {aux : Cusp.Reg.Region e t (Axes.origin e t) ax.L E k N L}
    {μ : MeasureTheory.Measure (ℝ × Icc lo up)} {data V : D → E}
    {T : ℝ} {W : ℕ → D → E}
    (sol : ClassicalLimit ax aux μ data W T V)
    {X : ℕ → D} {x : D} (hX : Tendsto X atTop (𝓝 x))
    (ht : θ x ∈ Ioo 0 T) {J : ℕ → ℝ} {J₀ m M : ℝ}
    (hJ : Tendsto J atTop (𝓝 J₀))
    (product : ∀ᶠ i in atTop, m ≤ J i * ‖directional e a (W i) (X i)‖ ∧
      J i * ‖directional e a (W i) (X i)‖ ≤ M) :
    m ≤ J₀ * ‖directional e a V x‖ ∧ J₀ * ‖directional e a V x‖ ≤ M := by
  have jet : Tendsto (fun i => directional e a (W i) (X i)) atTop
      (𝓝 (directional e a V x)) := sol.jets x ht X hX (e a)
  have h := hJ.mul jet.norm
  exact ⟨ge_of_tendsto h (product.mono fun _ hi => hi.1),
    le_of_tendsto h (product.mono fun _ hi => hi.2)⟩

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.graph_gradient_product_limit
