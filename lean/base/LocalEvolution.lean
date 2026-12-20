import OpenSolution
import PhysicalMax
import EarlyCylinder

/-!
# Starting the maximal solution at the entrance time

The first field already solves the physical equation on a short interval
past the entrance. Restricting this interval gives a first Cauchy step
in the prescribed state domain. Uniqueness then identifies the solutions
on all common prefixes.
-/
namespace Cusp.Reg
open Set Normal SimpleWave Strip StripNorm MeasureTheory

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν s r : ℝ} {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base f U : D → E}

theorem Geometry.evolve (geo : Geometry ax aux b A ν) (lc : LocalTheory ax aux b A Ω m base)
    {pre : Region e t (Axes.origin e t) ax.L E k N L}
    (eqns : pre.dir = aux.dir) (eqC : pre.C = aux.C) (sub : pre.sys.W ⊆ Ω)
    (hs : 0 < s) (hr : s < r) (seg : Segment ax pre f s U) :
    Tube ax aux 0 s U ∧ ∃ T field, Evolution ax aux b A Ω s T r U field := by
  obtain ⟨ε,he,wide⟩ := seg.padded
  have full : Tube ax aux (-ε) (s+ε) U := by
    refine ⟨wide.smooth,wide.per,?_⟩
    intro x hx
    obtain ⟨state,law⟩ := wide.phys x hx
    rw [eqns,eqC] at law
    exact ⟨lc.inside (sub state),law⟩
  have low := neg_nonpos.mpr he.le
  have initial := full.restrict (Icc_subset_Icc low (le_add_of_nonneg_right he.le))
  let q := min r (s+ε)
  have later : s < q := lt_min hr (lt_add_of_pos_right _ he)
  have cap : q ≤ r := min_le_left _ _
  have window : Icc s q ⊆ Icc (-ε) (s+ε) :=
    Icc_subset_Icc (low.trans hs.le) (min_le_right _ _)
  have step : CauchyStep e t a y b A ax.period Ω ax.cylinder s q
      (fun z => U (ax.cylinder s z)) U := by
    refine (full.restrict window).step geo.law (fun _ => rfl) ?_
    intro u hu z
    have hx : θ (ax.cylinder u z) ∈ Icc (-ε) (s+ε) := by
      rw [(ax.cylinder_coord u z).1]
      exact window hu
    exact sub (wide.phys _ hx).1
  obtain ⟨T,pos,last,maximal,field,smooth,per,early,seam,phys⟩ :=
    geo.physical_max lc.inside hs initial ⟨q,later,cap,step⟩
      (fun i j hi _ hj _ => lc.unique s i j hi hj U)
  exact ⟨initial,T,field,hs,pos,last,maximal,smooth,per,early,seam,phys⟩

end Cusp.Reg
