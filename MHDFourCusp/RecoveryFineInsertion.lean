import MHDFourCusp.RecoverySolveNormalized
import MHDFourCusp.RecoveryHits

/-!
# The differentiated normal singleton needs only the fine rows

The label row is not used in the fine energy. On an insertion in the
normal slot the fine row at a normalized state is invariant.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp
open PressureRows (Eigen)
open scoped ContDiff
open SmallFrozen (Coeff scaleCoeff scaleQ)

def normalFine (c : Coeff) (v : H) : Block :=
  (c.M v.1 + (c.J * c.σ) • v.1 + Normal.sigmaH c v • c.R,v.2,0)

set_option maxHeartbeats 1200000 in
theorem fine_insertion (e : Eigen) (z : Q) (v : H) :
    fine (operator e z (insertion v)) = normalFine ((symbols e).coeff z) v := by
  rw [operator_apply]
  simp [normalFine, fine, assemble, StripNorm.rowError, index,
    StripNorm.direction, insertion, normalIndex, sideIndex, Frame.embed_apply,
    StripNorm.column, Column.Coeff.along, Column.Coeff.D₀, Column.Coeff.s,
    Normal.sigmaH, smul_smul, add_comm, add_left_comm] <;> rfl

theorem normalFine_scale {c : Coeff} {ε : ℝ} (he : ε ≠ 0) (v : H) :
    normalFine (scaleCoeff ε c) v = normalFine c v := by
  have hs : Normal.sigmaH (scaleCoeff ε c) v • (scaleCoeff ε c).R =
      Normal.sigmaH c v • c.R := by
    change (-(ε⁻¹ * c.ℓ (c.M v.1 + ∑ j, c.D j (v.2 j)))) • (ε • c.R) =
      (-c.ℓ (c.M v.1 + ∑ j, c.D j (v.2 j))) • c.R
    rw [smul_smul, ← mul_neg, mul_right_comm, inv_mul_cancel₀ he, one_mul]
  simp only [normalFine, hs]
  rfl

theorem fine_insertion_scale (e : Eigen) {ε : ℝ} (he : ε ≠ 0) {z : Q}
    (hz : (symbols e).RegularAt z) (v : H) :
    fine (operator (e.scaled ε) (scaleQ ε z) (insertion v)) =
      fine (operator e z (insertion v)) := by
  rw [fine_insertion, fine_insertion, SmallFrozen.coeff_scale he hz, normalFine_scale he]

private theorem coeff_normalized_global {ε : ℝ} (he : ε ≠ 0) (e : Eigen) (z : Q) :
    (symbols (e.scaled ε)).coeff (scaleQ ε z) = scaleCoeff ε ((symbols e).coeff z) := by
  have hσ : ((symbols (e.scaled ε)).coeff (scaleQ ε z)).σ =
      ((symbols e).coeff z).σ := by
    let b := symbols e
    change -(ε⁻¹ * b.ℓ (b.M (Normal.Symbols.uk z) (ε • z.2.2.1) +
        ∑ i, b.D i z.1 (ε • z.2.2.2 i))) =
      -b.ℓ (b.M _ z.2.2.1 + ∑ i, b.D i z.1 (z.2.2.2 i))
    simp only [map_smul,← Finset.smul_sum,← smul_add,smul_eq_mul,inv_mul_cancel_left₀ he]
  have hRi : ((symbols (e.scaled ε)).coeff (scaleQ ε z)).Ri =
      ε • ((symbols e).coeff z).Ri := by
    funext i
    change ((symbols (e.scaled ε)).coeff z).Ri i = _
    rw [Normal.Symbols.coeff_Ri, fixed_vector_derivative_global e z he]
    rfl
  unfold scaleCoeff
  rw [← hRi, ← hσ]
  rfl

theorem fine_insertion_normalized (e : Eigen) {ε : ℝ} (he : ε ≠ 0) (z : Q) (v : H) :
    fine (operator (e.scaled ε) z (insertion v)) =
      normalFine ((symbols e).coeff (LowerMatrix.normalized ε z)) v := by
  let y := LowerMatrix.normalized ε z
  have h : scaleQ ε y = z := by
    rcases z with ⟨u,j,k⟩
    unfold y scaleQ LowerMatrix.normalized
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ he,one_smul]
  rw [fine_insertion, ← h, coeff_normalized_global he, normalFine_scale he]
  rw [h]

/-- Only the fixed-direction fine symbol is differentiated; the
retained normal input is not differentiated a second time. -/
theorem fine_hit_on_normalized {e : Eigen} {q : PressureRows.Chart} {x : Point} {ε : ℝ}
    (he : ε ≠ 0) (h : Smooth q x) (heq : q.e = e.scaled ε) (α : Word) (i : Index) :
    fine (hit q α i x) = step i (fun y => normalFine
        ((symbols e).coeff (LowerMatrix.normalized ε (state q y))) (normal q (α.erase i) x)) x := by
  let w := normal q (α.erase i) x
  let B : (Grad Q →L[ℝ] Rows) →L[ℝ] Block :=
    fine.comp (ContinuousLinearMap.apply ℝ Rows (insertion w))
  have hs : ContDiffAt ℝ ∞ (operator q.e ∘ state q) x :=
    (op_smooth h.regular).comp x h.packed
  have hb := jet_linear hs B [i]
  change step i (B ∘ (operator q.e ∘ state q)) x = fine (hit q α i x) at hb
  rw [← hb]
  congr 1
  funext y
  change fine (operator q.e (state q y) (insertion w)) = _
  rw [heq]
  exact fine_insertion_normalized e he _ _

end MHDFourCusp.MHD.PressureWord.Recovery
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.fine_insertion_scale

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.fine_hit_on_normalized
