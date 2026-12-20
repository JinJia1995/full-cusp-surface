import TerminalCoreCoverage
import FiberTrace
import Relabel
import Cylinder

namespace Cusp.SimpleWave.Axes

open Set Cusp.Strip Cusp.FromGraph Cusp.TerminalUpgrade

variable {ι : Type} {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

theorem continuousOn_withLabel (z : Icc lo up) :
    ContinuousOn (ax.withLabel z) (Icc (-R) R) := by
  rw [continuousOn_iff_continuous_restrict]
  let p : Icc (-R) R → Point n := fun a => Function.update z.val ax.k a.val
  have cp : Continuous p := by
    apply continuous_pi
    intro i
    by_cases h : i = ax.k
    · subst i
      simpa [p] using (continuous_subtype_val : Continuous (Subtype.val : Icc (-R) R → ℝ))
    · simpa [p,Function.update_of_ne h] using
        (continuous_const : Continuous (fun _ : Icc (-R) R => z.val i))
  have c : Continuous (fun a : Icc (-R) R => (ax.withLabel z a.val).val) := by
    convert cp using 1
    funext a
    simp only [withLabel,dif_pos a.property,p]
  exact continuous_induced_rng.mpr c

theorem labelLine_withLabel (s : ℝ) (z : Icc lo up) (q : ℝ)
    {p : ℝ} (hp : p ∈ Icc (-R) R) :
    ax.labelLine s (ax.withLabel z p) q = ax.labelLine s z q := by
  unfold labelLine
  rw [ax.point_withLabel s z hp]
  unfold labelLine
  exact fiber_shift ax.frame.2.1 _ _ _

/-- The estimates on the same closed chart position imply coverage of the
central physical slab on every transverse fiber. -/
theorem central_coverage {s d center : ℝ} (hR : 0 < R) {ref : ℝ → ℝ}
    {φ : Icc lo up → ℝ} (hφ : Continuous φ)
    (hl : ref (-R/4) ≤ center-3*d) (hr : center+3*d ≤ ref (R/4))
    (deviation : ∀ z, |φ z - ref (z.val ax.k)| ≤ d/2)
    (z : ℝ × Icc lo up) (hz : |z.1-center| ≤ 5*d/2) :
    ax.cylinder s z ∈ range (fun a => ax.labelLine s a (φ a)) := by
  have sub : Icc (-R/4) (R/4) ⊆ Icc (-R) R := by
    intro p hp
    exact ⟨by linarith only [hR,hp.1],by linarith only [hR,hp.2]⟩
  have continuous_fiber (u : Icc lo up) :
      ContinuousOn (fun p => φ (ax.withLabel u p)) (Icc (-R/4) (R/4)) :=
    (hφ.comp_continuousOn (ax.continuousOn_withLabel u)).mono sub
  have close (u : Icc lo up) (p : ℝ) (hp : p ∈ Icc (-R/4) (R/4)) :
      |φ (ax.withLabel u p) - ref p| ≤ d/2 := by
    simpa only [withLabel,dif_pos (sub hp),Function.update_self] using deviation (ax.withLabel u p)
  obtain ⟨p,hp,eq⟩ := fibers_cover_core hR (fun p u => φ (ax.withLabel u p))
    hl hr close continuous_fiber z.1 z.2 hz
  exact ⟨ax.withLabel z.2 p,(congrArg (ax.labelLine s (ax.withLabel z.2 p)) eq).trans
    (ax.labelLine_withLabel s z.2 z.1 (sub hp))⟩

end Cusp.SimpleWave.Axes

#print axioms Cusp.SimpleWave.Axes.central_coverage
