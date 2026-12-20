import TerminalGradientTransfer

namespace Cusp.TerminalUpgrade

open Set Filter
open Cusp.StripNorm Cusp.SimpleWave Cusp.Frame Cusp.Chain Cusp.Strip
open scoped Topology

/-- An exterior comparison bound at earlier times is inherited by the exact
finite-order solution, without a limit or extension of the comparison fields. -/
theorem exterior_jet_bound
    {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
    {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
    {ax : Axes e t a y θ l lo up R}
    {aux : Cusp.Reg.Region e t (Axes.origin e t) ax.L E k N L}
    {μ : MeasureTheory.Measure (ℝ × Icc lo up)} {data V : D → E}
    {T : ℝ} {W Y : ℕ → D → E}
    (sol : ClassicalLimit ax aux μ data W T V)
    {x : D} (ht : θ x ∈ Ioo 0 T) (bnd : ℝ) (j : κ)
    (hgerm : ∀ᶠ i in atTop, W i =ᶠ[𝓝 x] Y i)
    (hy : ∀ i, ‖directional e j (Y i) x‖ ≤ bnd) :
    ‖directional e j V x‖ ≤ bnd := by
  have lim := sol.jets x ht (fun _ => x) tendsto_const_nhds (e j)
  have bounded : ∀ᶠ i in atTop, ‖directional e j (W i) x‖ ≤ bnd := by
    filter_upwards [hgerm] with i hi
    calc
      ‖directional e j (W i) x‖ = ‖directional e j (Y i) x‖ := by
        change ‖fderiv ℝ (W i) x (e j)‖ = ‖fderiv ℝ (Y i) x (e j)‖
        rw [hi.fderiv_eq]
      _ ≤ bnd := hy i
  exact le_of_tendsto lim.norm bounded

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.exterior_jet_bound
