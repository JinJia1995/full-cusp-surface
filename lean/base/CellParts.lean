import Cell
import Embedding

/-!
# Integration by parts for a spatial word on a closed cell

The last letter differentiates the result of the preceding word.
After pulling the field back to the cell, multiply its scalar projection
by the test function and use this product as the sole nonzero component
of the flux. The two normal faces contribute zero because the test
vanishes there. No boundary condition is needed in the other directions.
-/
namespace Cusp.Reg
open Set Strip Chain MeasureTheory
open scoped ContDiff

variable {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {lo up : Point n} {e : κ → D} {σ : Fin (n+1) → κ}
  {L : Point n →L[ℝ] D}

set_option maxHeartbeats 1600000 in
theorem cell_parts (h : lo ≤ up) (o : D) (j : Fin (n+1))
    (normal : L (Pi.single j 1) = e (σ j)) (α : List κ)
    {g : D → E} (hg : ContDiff ℝ ∞ g) (φ : E →L[ℝ] ℝ)
    (ψ : Point n → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (zero : ∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) :
    (∫ z, ψ z.val * φ (mixed e (α ++ [σ j]) g (o + L z.val)) ∂Cell.cellVolume lo up) +
    (∫ z, fderiv ℝ ψ z.val (Pi.single j 1) * φ (mixed e α g (o + L z.val))
      ∂Cell.cellVolume lo up) = 0 := by
  let v : Point n := Pi.single j 1
  let X := fun z => o + L z
  let F := fun z => φ (mixed e α g (X z))
  let G := fun z => φ (mixed e (α ++ [σ j]) g (X z))
  let A := fun z => ψ z * G z
  let B := fun z => fderiv ℝ ψ z v * F z
  let P := fun z => (ψ z * F z) • v
  let DP := fun z => (fderiv ℝ (fun u => ψ u * F u) z).smulRight v
  have dX (z) : HasFDerivAt X L z := L.hasFDerivAt.const_add _
  have hX : Continuous X := continuous_const.add L.continuous
  have hF := Embedding.mixed_smooth e α hg
  have hA : Continuous A := hψ.continuous.mul (φ.continuous.comp
    ((Embedding.mixed_smooth e (α ++ [σ j]) hg).continuous.comp hX))
  have hB : Continuous B :=
    ((hψ.continuous_fderiv le_rfl).clm_apply continuous_const).mul
      (φ.continuous.comp (hF.continuous.comp hX))
  have derivative (z : Point n) :
      HasFDerivAt F (φ.comp ((fderiv ℝ (mixed e α g) (X z)).comp L)) z :=
    φ.hasFDerivAt.comp z (((contDiff_infty_iff_fderiv.mp hF).1 _).hasFDerivAt.comp z (dX z))
  have flux (z : Point n) (_ : z ∈ Icc lo up) : HasFDerivAt P (DP z) z :=
    (((hψ.differentiable le_rfl z).mul (derivative z).differentiableAt).hasFDerivAt.smul_const v)
  have div (z : Point n) : divergence (DP z) = A z + B z := by
    have coordinate (p : Point n →L[ℝ] ℝ) : divergence (p.smulRight v) = p v := by
      unfold divergence
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hi
        simp [v,Pi.single_apply,hi,Ne.symm hi]
      · simp
    unfold DP
    rw [coordinate,((hψ.differentiable le_rfl z).hasFDerivAt.mul (derivative z)).fderiv]
    change ψ z * φ (fderiv ℝ (mixed e α g) (X z) (L v)) + F z * fderiv ℝ ψ z v = _
    rw [show L v = _ from normal,mul_comm (F z)]
    unfold A G
    rw [Embedding.mixed_append]
    rfl
  have faces : ∀ i : Fin (n+1), ∀ y ∈ Icc (lo ∘ i.succAbove) (up ∘ i.succAbove),
      P (i.insertNth (up i) y) i = P (i.insertNth (lo i) y) i := by
    intro i y hy
    by_cases hi : i = j
    · subst i
      have bottom : j.insertNth (lo j) y ∈ Icc lo up :=
        Fin.insertNth_mem_Icc.mpr ⟨⟨le_rfl,h j⟩,hy⟩
      have top : j.insertNth (up j) y ∈ Icc lo up :=
        Fin.insertNth_mem_Icc.mpr ⟨⟨h j,le_rfl⟩,hy⟩
      simp [P,zero _ bottom (Or.inl (by simp)),zero _ top (Or.inr (by simp))]
    · simp [P,v,Pi.single_apply,hi,Ne.symm hi]
  have ia : IntegrableOn A (Icc lo up) := hA.continuousOn.integrableOn_compact isCompact_Icc
  have ib : IntegrableOn B (Icc lo up) := hB.continuousOn.integrableOn_compact isCompact_Icc
  have hi : IntegrableOn (fun z => divergence (DP z)) (Icc lo up) := by
    simp only [div]
    exact ia.add ib
  have balance := integral_divergence_zero h flux hi faces
  simp only [div] at balance
  rw [integral_add ia ib,← integral_subtype_comap measurableSet_Icc A,
    ← integral_subtype_comap measurableSet_Icc B] at balance
  exact balance

end Cusp.Reg
