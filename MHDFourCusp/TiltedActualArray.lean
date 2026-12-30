import MHDFourCusp.TiltedFixedArray

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp PressureRows

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def arrayValue (A : X →L[ℝ] Y) (a : Fin 2 → ℝ) (u : X) (v : Fin 2 → X) : Y :=
  A u - ∑ i, a i • A (v i)

def arrayChange (A D : X →L[ℝ] Y) (a b : Fin 2 → ℝ) (u : X) (v : Fin 2 → X) : Y :=
  D u - ∑ i, (a i • D (v i) + b i • A (v i))

theorem arrayLine {s : ℝ} {L : ℝ → ℝ} {dL : ℝ} {a : ℝ → Fin 2 → ℝ}
    {b : Fin 2 → ℝ} {O : ℝ → (X →L[ℝ] Y)} {D : X →L[ℝ] Y}
    (u : X) (v : Fin 2 → X)
    (hL : HasDerivAt L dL s) (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s)
    (hO : HasDerivAt O D s) :
    HasDerivAt (fun t => L t • arrayValue (O t) (a t) u v)
      (L s • arrayChange (O s) D (a s) b u v + dL • arrayValue (O s) (a s) u v) s := by
  have ev (w : X) : HasDerivAt (fun t => O t w) (D w) s :=
    (ContinuousLinearMap.apply ℝ Y w).hasFDerivAt.comp_hasDerivAt s hO
  exact tilted_fixed_array_derivative hL rfl ha (ev u) (fun i => ev (v i))

theorem arrayValue_le (A : X →L[ℝ] Y) (a : Fin 2 → ℝ) (u : X) (v : Fin 2 → X)
    {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖arrayValue A a u v‖ ≤ (1 + ∑ i, |a i|) * (‖A‖ * M) := by
  exact fixed_array_norm a _ _
    ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg A)))
    (fun i => ((A.le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg A))))

theorem arrayChange_le (A D : X →L[ℝ] Y) (a b : Fin 2 → ℝ) (u : X) (v : Fin 2 → X)
    {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖arrayChange A D a b u v‖ ≤
      (1 + ∑ i, |a i|) * (‖D‖ * M) + (∑ i, |b i|) * (‖A‖ * M) := by
  rw [arrayChange, Finset.sum_add_distrib, ← sub_sub, ← arrayValue]
  apply (norm_sub_le _ _).trans
  apply add_le_add (arrayValue_le D a u v hu hv)
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((A.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg A))) (abs_nonneg _)

theorem tiltedColumn_line_of_chart (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (u : Grad Q) (v : Fin 2 → Grad Q)
    {s dl : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s) :
    HasDerivAt (fun t => tiltedColumn e (Z t) (g t) (a t) u v)
      ((g s)⁻¹ • arrayChange (operator e (Z s)) (fderiv ℝ (operator e) (Z s) w) (a s) b u v +
         dl • arrayValue (operator e (Z s)) (a s) u v) s := by
  have ho := ((op_smooth hr).differentiableAt (by simp)).hasFDerivAt
  exact arrayLine u v hg ha (ho.comp_hasDerivAt s hZ)

theorem tiltedUnitFine_line_of_chart (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (u : Grad Q) (v : Fin 2 → Grad Q)
    {s dl : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s) :
    HasDerivAt (fun t => tiltedUnitFine e (Z t) (g t) (a t) u v)
      (((g s)⁻¹ • arrayChange (unitOp e (Z s)) (fderiv ℝ (unitOp e) (Z s) w) (a s) b u v +
         dl • arrayValue (unitOp e (Z s)) (a s) u v) |> fine) s := by
  have ho := ((unitOp_smooth hr).differentiableAt (by simp)).hasFDerivAt
  have hd := arrayLine u v hg ha (ho.comp_hasDerivAt s hZ)
  simpa only [tiltedUnitFine, arrayValue, map_smul, map_sub, map_sum] using
    fine.hasFDerivAt.comp_hasDerivAt s hd

end MHDFourCusp.MHD.PressureWord.Recovery.Product
