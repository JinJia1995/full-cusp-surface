import MHDFourCusp.SmallFrozenScale

/-!
# The principal part after the change of units

The frozen rows only see the transverse derivatives of J. The
normal derivative of J can therefore be large on the regular collars.
We record just the entries that need to agree in the two arrays.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp
open PressureRows (Eigen)

abbrev Col := Column.Data (Fin 2) State
abbrev Lines := Column.Dir (Fin 2) → Col

structure Match (ε : ℝ) (u v : Lines) : Prop where
  k : ∀ n, (u n).k = ε • (v n).k
  V : ∀ n, (u n).v = (ε*ε) • (v n).v
  W : ∀ n, (u n).w = (ε*ε) • (v n).w
  J : ∀ i, (u (.y i)).j = ε * (v (.y i)).j

variable {ε : ℝ} {z : Q} {e : Eigen} {u v : Lines}

theorem scalar_scale (he : ε ≠ 0) (c : Coeff) (h : Match ε u v) (n) :
    (scaleCoeff ε c).s (u n) = ε * c.s (v n) := by
  have hc (i) : (scaleCoeff ε c).C i = c.C i := rfl
  unfold Column.Coeff.s
  simp only [hc]
  simp only [scaleCoeff,h.V,h.W,h.k,Pi.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,← Finset.smul_sum,← smul_add,smul_eq_mul,mul_inv_cancel_left₀ he]
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · rw [mul_assoc ε ε, mul_inv_cancel_left₀ he]

private theorem pair (ε x : ℝ) (a : State) :
    (ε*x) • ε • a = (ε*ε) • x • a := by
  rw [smul_smul,smul_smul,mul_right_comm]

private theorem across (ε x : ℝ) (a : State) :
    x • (ε*ε) • a = (ε*ε) • x • a := smul_comm _ _ _

theorem v_scale (he : ε ≠ 0) (c : Coeff) (h : Match ε u v) :
    (StripNorm.rowError (scaleCoeff ε c) u).v = (ε*ε) • (StripNorm.rowError c v).v := by
  have hc (i) : (scaleCoeff ε c).C i = c.C i := rfl
  simp only [StripNorm.rowError,Column.Coeff.along,scalar_scale he c h,hc]
  simp only [scaleCoeff,h.V,h.k,
    Pi.smul_apply,smul_eq_mul,pair,map_smul,across,← Finset.smul_sum,← smul_add,← smul_sub]

theorem compat_scale (ε : ℝ) (c : Coeff) (h : Match ε u v) :
    (StripNorm.rowError (scaleCoeff ε c) u).compat =
      (ε*ε) • (StripNorm.rowError c v).compat := by
  funext i
  simp only [StripNorm.rowError,scaleCoeff,h.V,h.W,h.k,h.J,Pi.smul_apply,smul_eq_mul,
    pair,across,← Finset.smul_sum,← smul_sub]

theorem k_scale (he : ε ≠ 0) (c : Coeff) (h : Match ε u v) :
    (StripNorm.rowError (scaleCoeff ε c) u).k = ε • (StripNorm.rowError c v).k := by
  funext i
  simp only [StripNorm.rowError,Column.Coeff.D₀,Column.Coeff.along,scalar_scale he c h]
  simp only [scaleCoeff,h.k,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub,Finset.mul_sum]
  rw [mul_left_comm _ ε, mul_left_comm c.J ε]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def lines (ξ : Grad Q) : Lines := fun n => StripNorm.column (ξ (index n))

theorem principal_scale {η ξ : Grad Q} (he : ε ≠ 0) (hr : (symbols e).RegularAt z)
    (h : Match ε (lines η) (lines ξ)) :
    StripNorm.Frozen.principal (symbols (e.scaled ε)) none normalIndex sideIndex
      (scaleQ ε z,η) = scaleOut ε
        (StripNorm.Frozen.principal (symbols e) none normalIndex sideIndex (z,ξ)) := by
  unfold StripNorm.Frozen.principal
  simp only [coeff_scale he hr]
  exact Prod.ext (v_scale he _ h) (Prod.ext (compat_scale ε _ h) (k_scale he _ h))

end MHDFourCusp.MHD.PressureWord.SmallFrozen
