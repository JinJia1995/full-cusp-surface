import MHDFourCusp.PressureCoreForcingGlobal
import MHDFourCusp.RecoveryProductCoefficients

/-! Control the whole recovery operator in one fixed system of physical units.
The interpolation is for the regular coefficients; the paid projected
commutator uses its own two-point formula and normal pole. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)
open CoreProjection
open scoped ContDiff

def c₁ (a : ℝ) := (a-2)*(a-3)/2
def c₂ (a : ℝ) := -(a-1)*(a-3)*2
def c₃ (a : ℝ) := (a-1)*(a-2)*3/2

def Interpolates {F : Type*} [AddCommGroup F] [Module ℝ F] (f : ℝ → F) : Prop :=
  ∀ a : ℝ, a ≠ 0 → a • f a = c₁ a • f 1 + c₂ a • f 2 + c₃ a • f 3

theorem interpolates_laurent {F : Type*} [AddCommGroup F] [Module ℝ F]
    (x y z : F) : Interpolates (fun a : ℝ => x + a • y + a⁻¹ • z) := by
  intro a ha
  simp only [smul_add, smul_smul]
  rw [mul_inv_cancel₀ ha, one_smul]
  norm_num [c₁,c₂,c₃] <;> module

theorem interpolates_of_laurent {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ℝ → F) (x y z : F) (h : ∀ a, a ≠ 0 → f a = x + a • y + a⁻¹ • z) :
    Interpolates f := by
  intro a ha
  rw [h a ha, h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  exact interpolates_laurent x y z a ha

private theorem rowS_fixed (a : ℝ) (c : CoreProjection.C)
    (w : Column.Data (Fin 2) State) : (fixed a c).s w = a⁻¹*c.s w := by
  simp only [fixed, SmallFrozen.scaleCoeff, Column.Coeff.s, Column.Coeff.C_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

private def row0 (c : CoreProjection.C) (w : Lines) : Rows :=
  ( (w .t).j - ∑ j, c.d j * (w (.y j)).j,
    ((base c w).1,(base c w).2,fun i => (w .t).k i - ∑ j, c.d j * (w (.y j)).k i),
    (0,fun i => (w .t).w i + (∑ j, c.D j ((w (.y j)).w i)) +
      c.M (w (.y i)).v + c.s (w (.y i)) • c.R -
      (∑ j, (w (.y j)).k i • c.C j c.V),
      fun i => (w .t).k i - ∑ j, c.d j * (w (.y j)).k i))

private def row1 (c : CoreProjection.C) (w : Lines) : Rows :=
  (0, ((positive c w).1,(positive c w).2,0), (0,0,0))

private def kPole (c : CoreProjection.C) (w : Lines) (i : Fin 2) :=
  c.σ * (w .a).k i + c.J * c.s (w (.y i))

private def rowPole (c : CoreProjection.C) (w : Lines) : Rows :=
  (c.σ * (w .a).j + c.J * c.s (w .a), ((bad c w).1,0,kPole c w),
    (0,fun i => c.σ • (w .a).w i + c.s (w (.y i)) • (c.J • c.V), kPole c w))

private theorem full_rows_fixed {a : ℝ} (ha : a ≠ 0) (c : CoreProjection.C) (w : Lines) :
    assemble (StripNorm.rowError (fixed a c) w) =
      row0 c w + a • row1 c w + a⁻¹ • rowPole c w := by
  have hp := principal_fixed ha c w
  have hcancel (b : ℝ) (v : State) : (a⁻¹ * b) • a • v = b • v := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  have hk (i : Fin 2) : (StripNorm.rowError (fixed a c) w).k i =
      (w .t).k i - (∑ j, c.d j * (w (.y j)).k i) + a⁻¹ * kPole c w i := by
    simp only [StripNorm.rowError, Column.Coeff.D₀, Column.Coeff.along, rowS_fixed,
      smul_eq_mul, kPole]
    simp only [fixed, SmallFrozen.scaleCoeff]
    ring
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [assemble,row0,row1,rowPole,Prod.fst_add,Prod.smul_fst,
      smul_eq_mul, StripNorm.rowError, Column.Coeff.D₀, Column.Coeff.along,
      rowS_fixed]
    simp only [fixed,SmallFrozen.scaleCoeff]
    ring
  · simpa [assemble,row0,row1,rowPole] using congrArg Prod.fst hp
  · simpa [assemble,row0,row1,rowPole,bad] using congrArg Prod.snd hp
  · funext i
    simpa [assemble,row0,row1,rowPole,smul_eq_mul] using hk i
  · simp [assemble,row0,row1,rowPole]
  · funext i
    simp only [assemble,row0,row1,rowPole,Prod.snd_add,Prod.fst_add,Prod.smul_fst,
      Prod.smul_snd,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_zero,add_zero,
      StripNorm.rowError, Column.Coeff.along, rowS_fixed]
    simp only [fixed,SmallFrozen.scaleCoeff]
    simp only [smul_add,hcancel,smul_smul,mul_assoc]
    simp only [Column.Coeff.C]
    module
  · funext i
    simpa [assemble,row0,row1,rowPole,smul_eq_mul] using hk i

theorem operator_interpolates (e : Eigen) (z : Q) :
    Interpolates (fun a => operator (e.scaled a) z) := by
  intro a ha
  apply ContinuousLinearMap.ext
  intro ξ
  let w : Lines := fun j => StripNorm.column (ξ (index j))
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply]
  have h (b : ℝ) (hb : b ≠ 0) : operator (e.scaled b) z ξ =
      row0 ((symbols e).coeff z) w + b • row1 ((symbols e).coeff z) w +
        b⁻¹ • rowPole ((symbols e).coeff z) w := by
    rw [operator_apply,coeff_fixed_global hb]
    exact full_rows_fixed hb _ _
  exact interpolates_of_laurent _ _ _ _ h a ha

private theorem sigmaU_fixed_full (a : ℝ) (c : CoreProjection.C)
    (m : CoreProjection.Model) (v : State) :
    Normal.sigmaU (fixed a c) (fixedModel a m) v = a⁻¹ * Normal.sigmaU c m v := by
  simp [Normal.sigmaU, fixed, fixedModel, SmallFrozen.scaleCoeff,
    SmallFrozen.scaleModel, mul_neg] <;> ring

private theorem sigmaU_fixed_label {a : ℝ} (ha : a ≠ 0) (c : CoreProjection.C)
    (m : CoreProjection.Model) : Normal.sigmaU (fixed a c) (fixedModel a m)
      (a • c.R + c.J • c.V) =
       Normal.sigmaU c m c.R + a⁻¹ * Normal.sigmaU c m (c.J • c.V) := by
  rw [sigmaU_fixed_full]
  simp only [Normal.sigmaU, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← smul_add, smul_eq_mul]
  field_simp
  <;> ring

private def f0 (c : CoreProjection.C) (m : CoreProjection.Model) : Rows :=
  (m.L (c.J • c.V) - c.J * Normal.sigmaU c m c.R,
    ((force0 c m).1,(force0 c m).2, fun i => m.L (m.W i)),
    (0,fun i => -(m.MU (m.W i) c.V) - (∑ j, m.DU j (m.W i) (m.W j)) -
        Normal.sigmaU c m (m.W i) • c.R,fun i => m.L (m.W i)))

private def f1 (c : CoreProjection.C) (m : CoreProjection.Model) : Rows :=
  (m.L c.R, ((force1 c m).1,(force1 c m).2,0), (0,0,0))

private def fPole (c : CoreProjection.C) (m : CoreProjection.Model) : Rows :=
  (-(c.J * Normal.sigmaU c m (c.J • c.V)),
    (0,0,fun i => -(c.J * Normal.sigmaU c m (m.W i))),
    (0,fun i => -Normal.sigmaU c m (m.W i) • (c.J • c.V),
      fun i => -(c.J * Normal.sigmaU c m (m.W i))))

theorem forcing_interpolates (e : Eigen) (z : Q) :
    Interpolates (fun a => forcing (e.scaled a) z) := by
  let c := (symbols e).coeff z
  let m := (symbols e).model z
  apply interpolates_of_laurent _ (f0 c m) (f1 c m) (fPole c m)
  intro a ha
  have hc : (symbols (e.scaled a)).coeff z = fixed a c := coeff_fixed_global ha
  have hm : (symbols (e.scaled a)).model z = fixedModel a m := model_fixed_global ha
  have hh := forcing_fixed_global (e := e) (z := z) ha
  have hcancel (b : ℝ) (v : State) : (a⁻¹ * b) • a • v = b • v := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [forcing,StripNorm.Frozen.labelForcing,hc,hm,f0,f1,fPole,Prod.fst_add,
      Prod.smul_fst,smul_eq_mul,fixed,SmallFrozen.scaleCoeff]
    change m.L (a • c.R + c.J • c.V) - c.J * Normal.sigmaU (fixed a c)
        (fixedModel a m) (a • c.R + c.J • c.V) = _
    rw [sigmaU_fixed_label ha c m]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  · simpa [projectedForceAt,project_apply,extract,forcing,f0,f1,fPole] using congrArg Prod.fst hh
  · simpa [projectedForceAt,project_apply,extract,forcing,f0,f1,fPole] using congrArg Prod.snd hh
  · funext i
    simp only [forcing,StripNorm.Frozen.forcing,hc,hm,f0,f1,fPole,Prod.snd_add,Prod.fst_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_zero,
      add_zero,smul_eq_mul]
    change m.L (m.W i) - c.J * Normal.sigmaU (fixed a c) (fixedModel a m) (m.W i) = _
    rw [sigmaU_fixed_full]
    ring
  · simp [forcing, StripNorm.Frozen.roughForcing, f0, f1, fPole]
  · funext i
    simp only [forcing,StripNorm.Frozen.roughForcing,StripNorm.Frozen.waveForcing,hc,hm,
      f0,f1,fPole,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,Pi.zero_apply,smul_zero,add_zero]
    change -(m.MU (m.W i) c.V) - (∑ j, m.DU j (m.W i) (m.W j)) -
      Normal.sigmaU (fixed a c) (fixedModel a m) (m.W i) • (a • c.R + c.J • c.V) = _
    rw [sigmaU_fixed_full,smul_add,hcancel]
    simp only [smul_smul,neg_smul]
    module
  · funext i
    simp only [forcing,StripNorm.Frozen.roughForcing,StripNorm.Frozen.forcing,hc,hm,
      f0,f1,fPole,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,Pi.zero_apply,smul_zero,add_zero,smul_eq_mul]
    change m.L (m.W i) - c.J * Normal.sigmaU (fixed a c) (fixedModel a m) (m.W i) = _
    rw [sigmaU_fixed_full]
    ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
