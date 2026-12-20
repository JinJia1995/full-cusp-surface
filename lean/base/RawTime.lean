import RawEntries
import LocalRows

/-!
# The time coefficient of the unprojected rows

For a time input the operator returns (J v, 0, k). The geometry
coordinates therefore have constant coefficients, and the derivative
of the state coefficient is exactly the derivative of J times the
fixed V functional. Reconstructing the state gives the full time
correction with its original multiplicity.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Chain
open scoped ContDiff
noncomputable section

variable {κ ι E D : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def timeState (L : Output ι E →L[ℝ] ℝ) : State ι E →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.fst ℝ E (ι → E)).prod 0)

omit [Fintype ι] in
theorem timeState_apply (L : Output ι E →L[ℝ] ℝ) (c : ℝ) (v : State ι E) :
    L (c • v.1, 0, 0) = c * timeState L v := by
  have he : (c • v.1, 0, 0) = c • ((v.1, 0, 0) : Output ι E) := by
    apply Prod.ext
    · rfl
    · exact (smul_zero c : c • (0 : (ι → E) × (ι → ℝ)) = 0).symm
  rw [he, map_smul, smul_eq_mul]
  rfl

variable [DecidableEq ι] [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ]
  {q r : D → Q ι E}

/-- The differentiating direction i may be spatial or temporal. -/
theorem time_entry_H (e : κ → D) (i t a : κ) (y : ι → κ) (b : Symbols ι E)
    (L : Output ι E →L[ℝ] ℝ) (hq : ContDiff ℝ ∞ q)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (x : D) (j : HIndex ι E) :
    Commutator.directional e i (entry b t a y L (t, .inl j) ∘ q) x =
      directional e i (fun z => (q z).2.1.1) x * timeState L (hvec ι E j) := by
  have he : entry b t a y L (t, .inl j) ∘ q =
      fun z => (q z).2.1.1 * timeState L (hvec ι E j) := by
    funext z
    change L (op b t a y (q z) (Pi.single t (0, 0, hvec ι E j))) = _
    rw [op_time b t a y hta hy]
    exact timeState_apply L _ (hvec ι E j)
  have hj : DifferentiableAt ℝ (fun z => (q z).2.1.1) x :=
    ((contDiff_infty_iff_fderiv.mp hq).1 x).snd.fst.fst
  rw [he]
  exact DFunLike.congr_fun (hj.hasFDerivAt.mul_const' (timeState L (hvec ι E j))).fderiv (e i)

theorem time_entry_G (e : κ → D) (i t a : κ) (y : ι → κ) (b : Symbols ι E)
    (L : Output ι E →L[ℝ] ℝ) (q : D → Q ι E)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (x : D) (j : GIndex ι) :
    Commutator.directional e i (entry b t a y L (t, .inr j) ∘ q) x = 0 := by
  have he : entry b t a y L (t, .inr j) ∘ q = fun _ => L (0, 0, (gvec ι j).2) := by
    funext z
    change L (op b t a y (q z) (Pi.single t (0, gvec ι j, 0))) = _
    rw [op_time b t a y hta hy]
    simp
  rw [he, Commutator.directional, fderiv_const]
  rfl

/-- The positive term in the corrected scalar source, including words
with no time letter. There is no division by the spacing. -/
theorem timeTerm_eq (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (L : Output ι E →L[ℝ] ℝ) (α : List κ) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (x : D) :
    Composition.timeTerm e t Prod.fst α (entry b t a y L) component q r x =
      L (((α.count t : ℝ) * (lineVariation e t a y b q x .t).J) •
        (column (mixed e α (q-r) x)).v, 0, 0) := by
  rw [Composition.timeTerm, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [Fintype.sum_sum_type]
    simp only [if_true, time_entry_H e t t a y b L hq hta hy x,
      time_entry_G e t t a y b L q hta hy x, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Eq.trans ?_ (timeState_apply L ((α.count t : ℝ) *
      directional e t (fun z => (q z).2.1.1) x) (H ι E (mixed e α (q-r) x))).symm
    rw [mixedH_sub e α hq hr x]
    simp only [Finset.mul_sum, mul_assoc, component, Sum.elim_inl]
  · intro k _ hk
    exact Finset.sum_eq_zero fun _ _ => if_neg hk

end
end Cusp.StripNorm.Frozen
