import StrongPassage

/-!
# Initial values and spatial derivatives of an arbitrary development

The singular path starts at a positive time strictly before the end
of the solution. Thus the convergence of the physical values applies
at time zero. The traces of the smooth approximations identify that
limit on the exterior and identify the empty word of the prescribed
jets on the initial cell.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory SimpleWave StripNorm
open scoped Topology

variable {n k N : ℕ} {R L P D₀ c T : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {f : ℝ → E} {H : Set E} {U : Space n → E}
  {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)}

set_option maxHeartbeats 1800000 in
theorem jet_trace (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (dev : JetDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U) :
    (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
    (∀ x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → U x = (f ∘ longitudinal n) x) ∧
    Reg.WeakCell e none N pre.lo pre.up (Axes.origin e none) (spatial n) 0 U J := by
  obtain ⟨u,sm,out,_,jets,_,_,_,app,sol,_,_,_,_,_,_,hs,ht,_⟩ := dev
  have point (x : Space n) (hx : time n x = 0) :
      Tendsto (fun i => u i x) atTop (𝓝 (U x)) := by
    have live : time n x ∈ Ico 0 T := by rw [hx]; exact ⟨le_rfl,hs.trans ht⟩
    exact (sol.values x live).congr' (Eventually.of_forall fun i => app.trace i x hx)
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [← axes_period hr period hp]
    exact sol.per i
  · intro x hx far
    exact tendsto_nhds_unique_of_eventuallyEq (point x hx) tendsto_const_nhds
      (Eventually.of_forall fun i => out i x hx far)
  · exact Reg.weak_cell_of_jets e none N pre.lo pre.up (Axes.origin e none) (spatial n)
      0 u sm J jets U (fun z => point _ (by simp [Reg.liftCell,Axes.origin,time,e]))
        (fun i => (pre.chart.widths i).le)

end Cusp.Cartesian
