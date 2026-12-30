import MHDFourCusp.TiltedClockCount
import MHDFourCusp.TiltedActualArray

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)

def clockGrad (a : Fin 2 → ℝ) (w : Q) : Grad Q :=
  (Pi.single (none : Index) w : Grad Q) - ∑ j : Fin 2, a j • (Pi.single (sideIndex j) w : Grad Q)

theorem clockGrad_column (a : Fin 2 → ℝ) (w : Q) (j : Column.Dir (Fin 2)) :
    StripNorm.column (clockGrad a w (index j)) =
      clockInput a (StripNorm.column w) j := by
  cases j with
  | t =>
    simp [clockGrad,index,StripNorm.direction,sideIndex,clockInput,Fin.sum_univ_two,Finset.sum_apply]
  | a =>
    simp [clockGrad,index,StripNorm.direction,sideIndex,normalIndex,clockInput,clockScale,
      StripNorm.column,Fin.sum_univ_two,Finset.sum_apply]
    exact ⟨funext fun _ => rfl,funext fun _ => rfl⟩
  | y i =>
    fin_cases i <;>
      simp [clockGrad,index,StripNorm.direction,sideIndex,normalIndex,clockInput,clockScale,
        StripNorm.column,Fin.sum_univ_two,Finset.sum_apply,sub_eq_add_neg,neg_smul] <;>
      exact ⟨funext fun _ => rfl,funext fun _ => rfl⟩

/-- This is the time entry of the divided actual pressure operator,
with the original normal and both transverse matrices. -/
theorem actual_time_fine_rows (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) :
    let c := (symbols e).coeff z
    let r := timeFineAt c (clockInput a (StripNorm.column w))
    fine (tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w)) =
      g⁻¹ • (r.v,r.compat,r.k) := by
  have h : tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w) =
      g⁻¹ • operator e z (clockGrad a w) := by
    simp only [tiltedColumn, clockGrad, map_sub,map_sum,map_smul]
  rw [h,map_smul,operator_apply]
  simp only [clockGrad_column]
  rfl

def atSpacing (z : Q) (J : ℝ) : Q := (z.1,(J,z.2.1.2),z.2.2)

theorem coeff_atSpacing (e : Eigen) (z : Q) (J : ℝ) :
    (symbols e).coeff (atSpacing z J) = { (symbols e).coeff z with J := J } := by
  rcases z with ⟨u,⟨j,k⟩,v,w⟩
  rfl

/-- Vary only J in the actual time coefficient and keep the entire
word input fixed, including its geometric slots. -/
theorem actual_time_fine_explicitJ (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) :
    let F := fun J => fine (tiltedColumn e (atSpacing z J) g a
      (Pi.single none w) (fun i => Pi.single (sideIndex i) w))
    let r := explicitJTimeFine ((symbols e).coeff z) (clockInput a (StripNorm.column w))
    F 1 - F 0 = g⁻¹ • (r.v,r.compat,r.k) := by
  dsimp only
  rw [actual_time_fine_rows,actual_time_fine_rows,coeff_atSpacing,coeff_atSpacing,← smul_sub]
  rfl

def fineTuple (p : Coupling.Pieces (Fin 2) State) : Block := (p.v,p.compat,p.k)

theorem timeFine_affine (c : TimeCoeff) (u : Column.Dir (Fin 2) → TimeData) :
    fineTuple (timeFineAt c u) =
      c.J • fineTuple (explicitJTimeFine c u) +
        fineTuple (timeFineAt {c with J := 0} u) := by
  rw [timeFine_explicitJ]
  cases c
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [fineTuple,timeFineAt,StripNorm.rowError,Prod.smul_fst,Prod.fst_add,
      Column.Coeff.along,Column.Coeff.s,zero_smul,zero_add,add_zero,sub_zero,
      smul_add,smul_sub,add_smul,Column.Coeff.C_apply]
    abel
  · simp only [fineTuple,timeFineAt,StripNorm.rowError,Prod.smul_snd,Prod.smul_fst,
      Prod.snd_add,Prod.fst_add,Pi.smul_apply,Pi.add_apply,zero_smul,sub_zero]
    module
  · simp only [fineTuple,timeFineAt,StripNorm.rowError,Prod.smul_snd,Prod.snd_add,
      Column.Coeff.D₀,Column.Coeff.along,Column.Coeff.s,Pi.smul_apply,Pi.add_apply,smul_eq_mul,zero_mul,add_zero]
    ring

def actualTimeFine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) : Block :=
  fine (tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w))

def actualTimeSlope (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) : Block :=
  g⁻¹ • fineTuple (explicitJTimeFine ((symbols e).coeff z)
    (clockInput a (StripNorm.column w)))

theorem actual_time_fine_affine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    actualTimeFine e z g a w =
      z.2.1.1 • actualTimeSlope e z g a w + actualTimeFine e (atSpacing z 0) g a w := by
  unfold actualTimeFine actualTimeSlope
  simp only [actual_time_fine_rows,coeff_atSpacing]
  change g⁻¹ • fineTuple (timeFineAt ((symbols e).coeff z) (clockInput a (StripNorm.column w))) = _
  rw [timeFine_affine,smul_add,smul_comm g⁻¹ (((symbols e).coeff z).J)]
  rcases z with ⟨u,⟨j,k⟩,v,w'⟩
  rfl

/-- The time hit has the spacing derivative times the exact frozen
column, plus the full derivatives of the remaining coefficient maps. -/
theorem actual_time_fine_line_split (e : Eigen) (z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (w : Q) {s jdot : ℝ} {Cdot Bdot : Block}
    (hJ : HasDerivAt (fun r => (z r).2.1.1) jdot s)
    (hC : HasDerivAt (fun r => actualTimeSlope e (z r) (g r) (a r) w) Cdot s)
    (hB : HasDerivAt (fun r => actualTimeFine e (atSpacing (z r) 0) (g r) (a r) w) Bdot s) :
    HasDerivAt (fun r => actualTimeFine e (z r) (g r) (a r) w)
      (jdot • actualTimeSlope e (z s) (g s) (a s) w + (z s).2.1.1 • Cdot + Bdot) s := by
  have h := (hJ.smul hC).add hB
  rw [add_comm ((z s).2.1.1 • Cdot)] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun r => actual_time_fine_affine e (z r) (g r) (a r) w)

/-- The lapse is applied once, after the commuted equation is formed.
The remainder here is the full derivative of the other coefficients. -/
theorem scaled_signed_actual_time (e : Eigen) (z : Q) (g : ℝ) (hg : g ≠ 0)
    (a : Fin 2 → ℝ) (w : Q) (jdot : ℝ) (n : ℕ) (rest : Block) :
    g • (- (n : ℝ) • (jdot • actualTimeSlope e z g a w + rest)) =
      (-(n : ℝ) * jdot) • fineTuple
        (explicitJTimeFine ((symbols e).coeff z) (clockInput a (StripNorm.column w))) +
      (-(n : ℝ) * g) • rest := by
  simp only [actualTimeSlope,smul_add,smul_smul]
  have hc : g * (- (n : ℝ) * (jdot * g⁻¹)) = -(n : ℝ) * jdot := by
    field_simp [hg]
    <;> ring
  rw [hc,mul_comm g (-(n : ℝ))]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
