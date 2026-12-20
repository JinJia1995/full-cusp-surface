import GlobalTube
import BranchUniform

/-!
# Choosing the spatial comparison constant on a fixed time interval

A compact cell and a finite family of spatial derivatives give a
single upper bound for a smooth field. We can enlarge this bound
without changing the physical system or the times of the cell.
-/
namespace Cusp.Reg
open Set Chain SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

/-- A finite spatial bound can be chosen after fixing the solution,
the time interval and the derivative order. -/
theorem reference_level [Fintype κ] [DecidableEq κ] (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L) {V : D → E} (smooth : ContDiff ℝ ∞ V) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc aux.start aux.stop, ∀ z, ∀ α : List κ,
      α.length ≤ N+2 → t ∉ α →
      ‖mixed e α V (liftCell aux.lo aux.up (Axes.origin e t) ax.L s z)‖ + aux.gap ≤ M := by
  obtain ⟨B,bound⟩ := StripNorm.compact_word_bound e (N+2) aux.chart.chart
    (t₀ := aux.start) (t₁ := aux.stop) (f := V) (fun _ _ _ => smooth.contDiffAt)
  refine ⟨max 1 (B+aux.gap),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s hs z α hα _
  exact (add_le_add_right (bound α hα s hs z) aux.gap).trans (le_max_right _ _)

/-- Change only the spatial comparison constant. The physical system,
the state range and the times of the cell stay fixed. -/
def Region.withLevel {o : ℝ → D} {P : Point n →L[ℝ] D}
    (aux : Region e t o P E k N L) (M : ℝ) (hM : 0 ≤ M) :
    Region e t o P E k N M :=
  { aux with sys := { aux.sys with L := M, nonneg := hM }, size := le_rfl }

end Cusp.Reg
