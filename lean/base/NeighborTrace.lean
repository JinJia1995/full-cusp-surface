import SliceTrace
import CylinderSolve

/-!
# The auxiliary local problem depends only on the initial trace

The mass contains spatial derivatives only. Hence two smooth extensions
with a common trace define exactly the same neighborhood of that trace.
-/
namespace Cusp.Reg
open Set Chain Entry Weights Normal SimpleWave Strip StripNorm MeasureTheory
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {base g V : D → E} {outer : Set E}

theorem NeighborSolve.trace (solve : NeighborSolve ax aux V outer m base)
    (sV : ContDiff ℝ ∞ V) (sg : ContDiff ℝ ∞ g)
    (eq : ∀ x, θ x = aux.start → g x = V x) :
    NeighborSolve ax aux g outer m base := by
  obtain ⟨η,D₀,hη,step⟩ := solve
  refine ⟨η,D₀,hη,?_⟩
  intro f hf per outside inside small
  have clock (z : Point n) : θ (Axes.origin e t aux.start + ax.L z) = aux.start := by
    simp [Axes.origin,ax.time,ax.horizontal]
  refine step f hf per (fun x hx hz => (outside x hx hz).trans (eq x hx)) ?_ ?_
  · intro z hz
    rw [← eq _ (clock z)]
    exact inside z hz
  · have same (z : Icc aux.lo aux.up) :
        spatialDensity e t N f V (Axes.origin e t aux.start + ax.L z.val) =
        spatialDensity e t N f g (Axes.origin e t aux.start + ax.L z.val) := by
      refine Finset.sum_congr rfl ?_
      intro α ha
      rw [slice_trace_words ax eq (fun _ _ => sV.contDiffAt) (fun _ _ => sg.contDiffAt)
        α (Cell.mem_spatialWords.mp ha).2 _ (clock z)]
    unfold mass at small ⊢
    simp only [same]
    exact small

end Cusp.Reg
