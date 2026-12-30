import MHDFourCusp.PressureProjectedSampleTime
import MHDFourCusp.PressureCoreForcingGlobal
import MHDFourCusp.RecoveryProductLowerCore

/-! A raw projected sample retains the physical time-column bound. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Commutator Set
open PressureRows (Eigen Chart)
open Recovery.Product (Composition Data power extra lossTerm lowerCost Tame)
open scoped ContDiff

theorem norm_project_le (r : Rows) : ‖project r‖ ≤ ‖r‖ := by
  have h : ‖r.2.1‖ ≤ ‖r‖ := (norm_fst_le r.2).trans (norm_snd_le r)
  change ‖(r.2.1.1,r.2.1.2.1)‖ ≤ ‖r‖
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(norm_fst_le r.2.1).trans h,
    ((norm_fst_le r.2.1.2).trans (norm_snd_le r.2.1)).trans h⟩

theorem sample_extra_paid {q : Chart} {x : Point} {N : ℕ} {m U : ℝ}
    {e : Eigen} {α γ : Word} {i : Index} (d : Data q N m U x)
    (hr : (symbols e).RegularAt (state q x))
    (hα : α ∈ Hierarchy.lower N) (hs : ([i],γ) ∈ splits 1 α) :
    m ^ power α * ‖step i (projectedOp e ∘ state q) x
      (extra i (jet γ (gradient (state q)) x))‖ ≤ U * lossTerm q N m x := by
  have hh : step i (projectedOp e ∘ state q) x
      (extra i (jet γ (gradient (state q)) x)) =
      project (step i (operator q.e ∘ state q) x
        (extra i (jet γ (gradient (state q)) x))) := by
    by_cases hi : i = none
    · simp [extra,hi]
    · simp only [extra, if_neg hi]
      exact step_projected_sample_time d.smooth.packed (projectedOp_smooth hr)
        (op_smooth d.smooth.regular) i _
  rw [hh]
  exact (mul_le_mul_of_nonneg_left (norm_project_le _) (Real.rpow_nonneg d.pos.le _)).trans
    (d.extra_bound hα hs)

theorem sample_error_paid {q : Chart} {x : Point} {e : Eigen}
    {Ω : Set Q} {N : ℕ} {m U P T : ℝ} (d : Data q N m U x)
    (hr : (symbols e).RegularAt (state q x)) (hz : state q x ∈ Ω)
    (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
    (hA : Composition (N-1) (N-1) Ω U P (projectedOp e))
    (hF : Composition (N-1) (N-1) Ω U P (projectedForceAt e))
    {α : Word} (hα : α ∈ Hierarchy.lower N) :
    m^power α * ‖error α (projectedOp e) (projectedForceAt e) (state q) x‖ ≤
      lowerCost N U P * (T + lossTerm q N m x) := by
  have hY := d.lower_tame hy
  have ha : Tame (N-1) m T P (projectedOp e ∘ state q) x :=
    fun β hb => hA d.pos d.small hT d.smooth.packed hz hY β hb hb
  have hf : Tame (N-1) m T P (projectedForceAt e ∘ state q) x :=
    fun β hb => hF d.pos d.small hT d.smooth.packed hz hY β hb hb
  exact d.lower_error_core hα hT hy hP ha (fun hs => sample_extra_paid d hr hα hs) hf

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.sample_error_paid
