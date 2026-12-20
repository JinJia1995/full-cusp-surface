import LevelStability
import EntryTransfer

/-!
# The first spatial jet in a moving comparison region

One bound for short spatial words controls the value, the longitudinal
derivative and all transverse derivatives at the same physical point.
The product and function spaces carry the maximum norm. For a word
of the reference solution alone we use the given bound on the larger
fixed cell, independently of the initial mass.
-/
namespace Cusp.Reg
open FromGraph Strip Chain Set

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {M : ℝ} {k : Fin (n+1)} {R : Region e t o L E K N M}

omit [DecidableEq κ] [Fintype κ] in
theorem MovingRegion.reference_word (P : MovingRegion R k) {U V : D → E}
    (sol : Live R k U V) (s : ℝ) (hs : s ∈ Icc R.start R.stop)
    (z : Point n) (hz : z ∈ Icc (P.d.left s) (P.d.right s))
    (Δ : D) (hv : Function.Periodic V Δ) (α : List κ) (hα : α.length ≤ N+2) (ht : t ∉ α) :
    ‖mixed e α V (o s + L z + Δ)‖ ≤ M := by
  have wide : z ∈ Icc R.lo R.up :=
    ⟨(P.d.outer hs.1).1.trans hz.1,hz.2.trans (P.d.outer hs.1).2⟩
  have h := sol.regular.ref s hs ⟨z,wide⟩ α hα ht
  rw [level_periodic_word hv]
  exact (le_add_of_nonneg_right R.pos.le).trans (h.trans R.size)

variable [CompleteSpace E] [Fintype ι]

set_option maxHeartbeats 1400000 in
theorem MovingRegion.jet_closeness (P : MovingRegion R k) (a : κ) (y : ι → κ)
    (ha : a ≠ t) (hy : ∀ i, y i ≠ t) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
      mass e t N R.lo R.up o L U V R.start ≤ δ^2 →
      ∀ s ∈ Icc R.start R.stop, ∀ z ∈ Icc (P.d.left s) (P.d.right s),
      ∀ Δ : D, Function.Periodic U Δ → Function.Periodic V Δ →
      ‖spatialJet e a y U (o s + L z + Δ) - spatialJet e a y V (o s + L z + Δ)‖ ≤ η := by
  obtain ⟨A,hA,embed⟩ := cone_low_uniform (E := E) (P.d.widths le_rfl)
    L e t R.dir R.sys.spatial P.d.cell.normal R.order
  obtain ⟨G,ε,hG,hε,bound⟩ := R.sys.cone_comparison P.d P.speed R.order R.pos
  let q := η / (1+A)
  have hq : 0 < q := div_pos hη (by positivity)
  have scale : A*q ≤ η := by
    unfold q
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+A),mul_comm A]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le
  obtain ⟨δ,hδ,small⟩ := shrink_small hG hε hq
  obtain ⟨he,hg⟩ := small 1 δ zero_le_one le_rfl hδ.le le_rfl
  simp only [one_mul] at he hg
  refine ⟨δ,hδ,?_⟩
  intro U V sol init s hs z hz Δ hu hv
  have grow := (bound U V sol.regular sol.sides (init.trans he) s hs).1
  have size : P.d.movingMass N U V s ≤ q^2 :=
    grow.trans ((mul_le_mul_of_nonneg_left init hG.le).trans hg)
  have rt : Real.sqrt (P.d.movingMass N U V s) ≤ q :=
    (Real.sqrt_le_sqrt size).trans_eq (Real.sqrt_sq hq.le)
  have word (α : List κ) (hα : α.length ≤ K+1) (ht : t ∉ α) :
      ‖mixed e α U (o s + L z + Δ) - mixed e α V (o s + L z + Δ)‖ ≤ η := by
    rw [level_periodic_word hu,level_periodic_word hv]
    have low := embed _ _ (P.d.nested hs.2).1 (P.d.nested hs.2).2 (o s)
      U V sol.regular.hu sol.regular.hv α hα ht ⟨z,hz⟩
    exact low.trans ((mul_le_mul_of_nonneg_left rt hA).trans scale)
  simp only [Prod.norm_def,max_le_iff]
  refine ⟨word [] (by simp) (by simp),word [a] (by simp) (by simp [Ne.symm ha]),
    (pi_norm_le_iff_of_nonneg hη.le).mpr ?_⟩
  intro i
  exact word [y i] (by simp) (by simp [Ne.symm (hy i)])

end Cusp.Reg
