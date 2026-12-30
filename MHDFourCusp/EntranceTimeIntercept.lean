import MHDFourCusp.EntranceSignedSingleton

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The remaining time coefficient at frozen J=0 acts only on the
geometric slots of the fixed input. This is a coefficient evaluation,
not a choice of a degenerate physical chart. -/
theorem fine_time_intercept (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData) :
    let L := ∑ j, h.k j • c.Ri j
    timeFineAt {c with J := 0} (clockInput a h) =
      ⟨-clockC c a L, (fun i => a i • (L + h.j • c.V)),
        (fun i => clockρ c a * h.k i)⟩ := by
  have ext' {P Q : Coupling.Pieces (Fin 2) State}
      (hv : P.v = Q.v) (hc : P.compat = Q.compat) (hk : P.k = Q.k) : P = Q := by
    cases P
    cases Q
    cases hv
    cases hc
    cases hk
    rfl
  apply ext'
  · have hc : ({c with J := 0} : TimeCoeff).C = c.C := rfl
    simp only [hc, timeFineAt, StripNorm.rowError, Column.Coeff.s, clockInput, clockScale,
      clockC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, neg_zero, map_add,
      mul_zero, zero_mul, zero_smul, smul_zero, map_zero, add_zero, zero_add,
      sub_zero, smul_smul, smul_neg, neg_mul, neg_smul, Fin.sum_univ_two, smul_add, map_neg, map_smul]
    module
  · funext i
    simp only [timeFineAt, StripNorm.rowError, clockInput, clockScale,
      zero_mul, zero_smul, zero_sub, sub_zero, smul_smul, neg_mul, neg_smul,
      Fin.sum_univ_two, smul_add]
    module
  · funext i
    simp only [timeFineAt, StripNorm.rowError, clockInput, clockScale,
      Column.Coeff.D₀, Column.Coeff.along, clockρ, smul_eq_mul, Fin.sum_univ_two, mul_zero,
      zero_mul, zero_add, add_zero]
    ring

/-- Before differentiating, the signed fine images lose the common
geometric slope combination from the state image. -/
theorem fine_time_intercept_images (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData) :
    let L := ∑ j, h.k j • c.Ri j
    let r := timeFineAt {c with J := 0} (clockInput a h)
    Coupling.imageZ c r = c.M (clockC c a (h.j • c.V)) ∧
      ∀ i, Coupling.imageB c r i =
        a i • (c.M L + h.j • c.M c.V) - (clockρ c a * h.k i) • c.R := by
  rw [fine_time_intercept]
  constructor
  · let L := ∑ j, h.k j • c.Ri j
    change c.M (-clockC c a L + ∑ i, c.C i (a i • (L + h.j • c.V))) = _
    have hCa (u : State) : clockC c a u = ∑ i, a i • c.C i u := by
      simp only [clockC, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    have hsum : (∑ i, c.C i (a i • (L + h.j • c.V))) =
        clockC c a L + clockC c a (h.j • c.V) := by
      simp only [hCa, map_smul, map_add, smul_add, Finset.sum_add_distrib]
    rw [hsum, neg_add_cancel_left]
  · intro i
    simp only [Coupling.imageB, map_smul, map_add]

/-- A germwise coefficient formula usable for differentiating the
intercept in `entrance_fine_word_signed`. Only the inverse lapse and the
geometric slots occur, not the state word slots V and W. -/
theorem actual_time_intercept_rows (e : PressureRows.Eigen) (z : Q)
    (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    let c := (symbols e).coeff z
    let h := StripNorm.column w
    let L := ∑ j, h.k j • c.Ri j
    actualTimeFine e (atSpacing z 0) g a w =
      g⁻¹ • (-clockC c a L, (fun i => a i • (L + h.j • c.V)),
        (fun i => clockρ c a * h.k i)) := by
  dsimp only
  unfold actualTimeFine
  rw [actual_time_fine_rows, coeff_atSpacing, fine_time_intercept]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
