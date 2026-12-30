import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedMovingSoftSobolev
import MHDFourCusp.TiltedMaterialShrinkPacked

/-!
# Layer-to-layer comparison for the actual lower words

The bound is for the density on the same physical slice. The common
rate includes the cost of twice replacing a removed square root of
physical spacing. The mass used by the shrinking-cell embedding is
derived term by term on that slice.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6600

noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Cusp.Cell Cusp.Chain Set MeasureTheory
open PressureRows (Chart)
open Recovery.Product (power positive_mem)

variable {q : Chart} {F : Point → Point} {x : Point}
  {n N : ℕ} {m w r ε ξ : ℝ}

theorem density_nonneg (hw : 0 ≤ w) (hJ : 0 ≤ q.J (F x)) :
    0 ≤ plainDensity q F ε n w x := by
  exact Finset.sum_nonneg fun β _ => mul_nonneg (Real.rpow_nonneg hw _)
    ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ))

theorem size_sq (hw : 0 ≤ w) (hJ : 0 ≤ q.J (F x)) :
    (plainSize q F ε n w x)^2 = plainDensity q F ε n w x :=
  Real.sq_sqrt (density_nonneg hw hJ)

theorem density_ratio (hn : 0 < n) (hN : n+1 ≤ N)
    (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) (hξ : ξ ≤ 9/10)
    (hJ : 0 ≤ q.J (F x)) :
    let A := base (level N n) r m
    let B := base (level N (n+1)) r m
    A^(-ξ) * (A/m) * plainDensity q F ε (n+1) A x ≤
      rate (level N n) r m * plainDensity q F ε (n+1) B x := by
  intro A B
  have ap : 0 < A := base_pos _ (hm.trans_le hr) hm
  have bp : 0 < B := base_pos _ (hm.trans_le hr) hm
  rw [plainDensity,plainDensity,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα => ?_
  have raw : 0 ≤ plainRaw q F ε (n+1) α x :=
    (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)
  have item : A^(-ξ) * (A/m) * (A/B)^(power α + power α) ≤ rate (level N n) r m :=
    square_cost hn hN (word_bound hα) (word_bound hα) hm hr hr₁ hξ
  rw [← two_mul,Real.div_rpow ap.le bp.le,← mul_div_assoc] at item
  rw [← mul_assoc,← mul_assoc (rate _ _ _)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.rpow_pos_of_pos bp _)).mp item) raw

theorem physical_to_base {a : ℝ} (hw : 0 < w) (hm : 0 < m) (hmw : m ≤ w)
    (ha : a ≤ 1) :
    m^(-a) ≤ w^(-a) * (w/m) := by
  have ratio : 1 ≤ w/m := (one_le_div hm).mpr hmw
  calc
    m^(-a) = w^(-a) * (w/m)^a := by
      rw [Real.div_rpow hw.le hm.le,← mul_div_assoc,← Real.rpow_add hw,neg_add_cancel,
        Real.rpow_zero,one_div,Real.rpow_neg hm.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ratio ha)
        (Real.rpow_nonneg hw.le _)

theorem from_previous (hn : 0 < n) (hN : n+1 ≤ N)
    (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) (hξ : ξ ≤ 9/10)
    (hJ : 0 ≤ q.J (F x)) :
    let A := base (level N n) r m
    let B := base (level N (n+1)) r m
    m^(-ξ) * (plainSize q F ε (n+1) A x)^2 ≤
      rate (level N n) r m * plainDensity q F ε (n+1) B x := by
  intro A B
  have ha := level_mem hn (by omega : n ≤ N)
  have ap : 0 < A := base_pos _ (hm.trans_le hr) hm
  rw [size_sq ap.le hJ]
  exact (mul_le_mul_of_nonneg_right
    (physical_to_base ap hm (lower ha.2 hm hr) (hξ.trans (by norm_num)))
    (density_nonneg ap.le hJ)).trans (density_ratio hn hN hm hr hr₁ hξ hJ)

theorem physical_mass (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] Point)
    (v : Point) (E : ℝ) (N : ℕ) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hJ : ∀ z : Icc a b, m ≤ q.J (F (v + L z.val)))
    (hJ₁ : ∀ z : Icc a b, q.J (F (v + L z.val)) ≤ 1)
    (hsum : let d := fun z : Icc a b => plainDensity q F ε N w (v + L z.val)
      Integrable d (cellVolume a b) ∧ (∫ z, d z ∂cellVolume a b) ≤ E) :
    ScaleMass a b L Cartesian.e none v (state q ∘ F) (MaterialShrink.energyUnits ε)
      m w E N := by
  refine ⟨_,hsum.1,hsum.2,?_⟩
  intro α ha hn z
  have hj := hm.trans (hJ z)
  let y := v + L z.val
  refine le_trans ?_ (Finset.single_le_sum (f := fun β =>
    w^(2*power β) * plainRaw q F ε N β y)
    (fun β _ => mul_nonneg (Real.rpow_nonneg hw _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hj))) (positive_mem ha hn))
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hJ z) (sq_nonneg _)).trans
      (StripNorm.full_sq _ _ hj (hJ₁ z))) (Real.rpow_nonneg hw _)

#print axioms density_ratio
#print axioms from_previous
#print axioms physical_mass
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

