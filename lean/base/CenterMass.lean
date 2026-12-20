import GlobalTube
import CylinderMass

/-!
# Volume and reference bounds on the central cylinder

The longitudinal interval is bounded and the transverse cell is compact.
Over a closed time interval each spatial derivative of the reference is
bounded on their product. Summing the nonnegative bounds over the finite
set of words gives a single constant for the volume and the derivatives.
-/
namespace Cusp.Reg
open Set SimpleWave Strip Chain MeasureTheory

open scoped ContDiff

variable {n : ℕ}

def centerSet (lo up : Point n) (p d : ℝ) : Set (ℝ × Icc lo up) :=
  {z | |z.1-p| ≤ 3*d}

theorem center_compact (lo up : Point n) (p d : ℝ) : IsCompact (centerSet lo up p d) := by
  have eq : centerSet lo up p d =
      Metric.closedBall p (3*d) ×ˢ (univ : Set (Icc lo up)) := by
    ext z
    simp [centerSet,Metric.mem_closedBall,Real.dist_eq]
  rw [eq]
  exact (isCompact_closedBall _ _).prod isCompact_univ

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem center_mass [Fintype κ] [DecidableEq κ]
    (ax : Axes e t a y θ l lo up R) (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (s r p d : ℝ) (base : D → E) (smooth : ContDiff ℝ ∞ base) :
    ∃ L : ℝ, 0 ≤ L ∧ m.real (centerSet lo up p d) ≤ L ∧
      ∀ v ∈ Icc s r, ∀ z ∈ centerSet lo up p d,
      ∀ α ∈ Cell.spatialWords t (2*Weights.sob (n+1)+2),
        ‖mixed e α base (ax.cylinder v z)‖ ≤ L := by
  let S := centerSet lo up p d
  let B := Cell.spatialWords t (2*Weights.sob (n+1)+2)
  have compact : IsCompact (Icc s r ×ˢ S) := isCompact_Icc.prod (center_compact lo up p d)
  have bound (α : List κ) := compact.exists_bound_of_continuousOn
    (((Composition.smooth e α smooth).continuous.comp ax.cylinder_continuous).continuousOn)
  choose C hC using bound
  let A := fun α => max 0 (C α)
  have nonneg (α : List κ) (_ : α ∈ B) : 0 ≤ A α := le_max_left _ _
  have total : 0 ≤ ∑ α ∈ B, A α := Finset.sum_nonneg nonneg
  refine ⟨m.real S + ∑ α ∈ B, A α,add_nonneg measureReal_nonneg total,
    le_add_of_nonneg_right total,?_⟩
  intro v hv z hz α hα
  have one : ‖mixed e α base (ax.cylinder v z)‖ ≤ A α :=
    (hC α (v,z) ⟨hv,hz⟩).trans (le_max_right _ _)
  exact one.trans ((Finset.single_le_sum nonneg hα).trans (le_add_of_nonneg_left measureReal_nonneg))

end Cusp.Reg
