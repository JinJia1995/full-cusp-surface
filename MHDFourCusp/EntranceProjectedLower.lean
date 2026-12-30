import MHDFourCusp.EntranceMixedClockHits
import MHDFourCusp.TiltedRawUnscaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Chart Data Frame Axis D axis)
open scoped ContDiff

/-- In the projected lower part the weak residual is multiplied by J.
The transverse geometry appears in the scaled slot ε k, not k itself. -/
theorem projectedLower_amplitude (e : Eigen) (d h : PressureRows.Data) (ε : ℝ)
    (he : ε ≠ 0) (hv : DifferentiableAt ℝ e.vector (d.U,d.K)) :
    let f := e.frame (unpackValue (LowerMatrix.normalized ε (pack d)))
    projectedLower (e.scaled ε) d h =
      -(ε • f.fixedProject (f.low h.U)) -
        f.σ • (ε • f.RU h.U + f.turn (ε • h.K)) -
        (d.J*f.σ) • h.V - (f.ΛU h.U) • (ε • f.V) := by
  let u := unpackValue (LowerMatrix.normalized ε (pack d))
  let f := e.frame u
  let F := (e.scaled ε).frame d
  have he' : ε * ε⁻¹ = 1 := mul_inv_cancel₀ he
  have hV : ε • f.V = d.V := smul_inv_smul₀ he _
  have hW (i : Axis) : ε • f.W i = d.W i := smul_inv_smul₀ he _
  have hRU : F.RU h.U = ε • f.RU h.U := by
    change fderiv ℝ (fun z => ε • e.vector z) (d.U,d.K) (h.U,0) =
      ε • fderiv ℝ e.vector (d.U,d.K) (h.U,0)
    rw [fderiv_const_smul hv, ContinuousLinearMap.smul_apply]
  have hRK (i : Axis) : F.RK i = ε • f.RK i := by
    change D (axis i) (fun z => ε • e.vector z) (d.U,d.K) =
      ε • D (axis i) e.vector (d.U,d.K)
    simp only [D,fderiv_const_smul hv,ContinuousLinearMap.smul_apply]
  have hturn : F.turn h.K = f.turn (ε • h.K) := by
    simp only [Frame.turn,hRK,Pi.smul_apply,smul_eq_mul,smul_smul,mul_comm]
  have hσ : F.σ = f.σ := LowerMatrix.shift e ε (pack d)
  have hProj (v : State) : F.fixedProject v = f.fixedProject v := by
    change v - (ε⁻¹ * e.ℓ v) • (ε • e.vector (d.U,d.K)) =
      v - (e.ℓ v) • e.vector (d.U,d.K)
    rw [smul_smul,mul_comm _ ε,← mul_assoc,he',one_mul]
  have hLow : F.low h.U = ε • f.low h.U := by
    change F.MU h.U d.V + ∑ i, F.DU i h.U (d.W i) =
      ε • (f.MU h.U f.V + ∑ i, f.DU i h.U (f.W i))
    rw [← hV]
    have hMu : F.MU h.U = f.MU h.U := rfl
    have hDu (i : Axis) : F.DU i h.U = f.DU i h.U := rfl
    rw [hMu]
    simp only [hDu,← hW,map_smul,Finset.smul_sum,smul_add]
  change -F.fixedProject (F.low h.U) - F.σ • F.R' h -
      (d.J*F.σ) • h.V - (F.ΛU h.U) • F.V = _
  rw [hProj,hLow,hσ,Frame.R',hRU,hturn]
  have hΛ : F.ΛU h.U = f.ΛU h.U := rfl
  rw [hΛ,show F.V = ε • f.V from hV.symm]
  simp only [Frame.fixedProject,map_smul,smul_eq_mul,smul_sub,smul_smul]
  module

def projectedLowerState (f : Frame) (u : State) : State :=
  -f.fixedProject (f.low u) - f.σ • f.RU u - (f.ΛU u) • f.V

/-- At the actual entrance word, the linear projected value remainder can
be paired with a weak test at cost m^(-1/2). The normalized coefficients
are tested at this point only. -/
theorem entrance_projected_lower_pair
    (q : Chart) (F : Point → Point) (x : Point) (e : Eigen) (α : Word) (N : ℕ)
    (m ε C Z U : ℝ) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (heq : q.e = e.scaled ε) (hmJ : m ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (hn : α.length ≤ N) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hR : DifferentiableAt ℝ e.vector (q.args (F x)))
    (hweight : m ^ power α * (Real.sqrt (q.J (F x)) * Z) ≤ U)
    (hcoef : let f := e.frame (unpackValue (LowerMatrix.normalized ε (state q (F x))))
      (∀ u, ‖projectedLowerState f u‖ ≤ C*‖u‖) ∧
      (∀ k, ‖f.σ • f.turn k‖ ≤ C*‖k‖) ∧ |f.σ| ≤ C) :
    let h := unpackValue (pulledStateJet q F α x)
    let R := projectedLower q.e (q.data (F x)) h
    m ^ (2*power α) * (Z * ‖R‖) ≤
      m ^ (-(1/2 : ℝ)) * (U * (3*C*pulledScaledSize q F ε N m x)) := by
  intro h R
  let J := q.J (F x)
  let w := pulledStateJet q F α x
  let v := SmallDensity.scaled ε w
  let S := pulledScaledSize q F ε N m x
  let f := e.frame (unpackValue (LowerMatrix.normalized ε (state q (F x))))
  have hJ : 0 ≤ J := hm.le.trans hmJ
  have hW : 0 ≤ m ^ power α := Real.rpow_nonneg hm.le _
  obtain ⟨hstrong,hweak⟩ := pulled_scaled_geometry_and_state q F ε x hm hJ hJ₁ ha hn
  change m ^ power α * ‖v - Cusp.Frame.πH (Fin 2) State v‖ ≤ S at hstrong
  rw [Cusp.Frame.complement] at hstrong
  have hvU : ‖h.U‖ ≤ ‖((v.1,v.2.1,0):Q)‖ := by
    change ‖v.1‖ ≤ _
    exact norm_fst_le ((v.1,v.2.1,0):Q)
  have hvK : ‖ε • h.K‖ ≤ ‖((v.1,v.2.1,0):Q)‖ := by
    change ‖v.2.1.2‖ ≤ ‖((v.1,v.2.1,0):Q)‖
    exact (norm_snd_le v.2.1).trans ((norm_fst_le
      ((v.2.1,0) : Normal.Geometry (Fin 2) × Normal.State (Fin 2) State)).trans (norm_snd_le ((v.1,v.2.1,0):Q)))
  have hvV : ‖h.V‖ ≤ ‖v‖ := by
    change ‖v.2.2.1‖ ≤ ‖v‖
    exact (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))
  have hJu : Real.sqrt J ≤ 1 := Real.sqrt_le_one.mpr hJ₁
  have hVV : m ^ power α * (J * ‖h.V‖) ≤ S := calc
    _ = Real.sqrt J * (m ^ power α * (Real.sqrt J * ‖h.V‖)) := by
      calc
        _ = m ^ power α * ((Real.sqrt J)^2 * ‖h.V‖) := by rw [Real.sq_sqrt hJ]
        _ = _ := by ring
    _ ≤ Real.sqrt J * S :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvV (Real.sqrt_nonneg _)) hW).trans hweak)
        (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hJu
  have hR_eq : R = ε • projectedLowerState f h.U -
      f.σ • f.turn (ε • h.K) - (J*f.σ) • h.V := by
    change projectedLower q.e (q.data (F x)) h = _
    rw [heq, projectedLower_amplitude e (q.data (F x)) h ε he.ne' hR]
    change -(ε • f.fixedProject (f.low h.U)) -
        f.σ • (ε • f.RU h.U + f.turn (ε • h.K)) -
        (J*f.σ) • h.V - (f.ΛU h.U) • (ε • f.V) = _
    simp only [projectedLowerState,smul_add,smul_sub,smul_neg,smul_smul]
    module
  have hcoef' : (∀ u, ‖projectedLowerState f u‖ ≤ C*‖u‖) ∧
      (∀ k, ‖f.σ • f.turn k‖ ≤ C*‖k‖) ∧ |f.σ| ≤ C := hcoef
  have hRle : ‖R‖ ≤ C*‖h.U‖ + C*‖ε • h.K‖ + C*(J*‖h.V‖) := by
    rw [hR_eq]
    have hlin : ‖ε • projectedLowerState f h.U‖ ≤ C*‖h.U‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
      exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans (hcoef'.1 _)
    have hres : ‖(J*f.σ) • h.V‖ ≤ C*(J*‖h.V‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hJ,mul_assoc J,mul_left_comm J]
      exact mul_le_mul_of_nonneg_right hcoef'.2.2 (mul_nonneg hJ (norm_nonneg _))
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hlin (hcoef'.2.1 _))) hres)
  have hWE : m ^ power α * ‖R‖ ≤ 3*C*S := calc
    _ ≤ m ^ power α * (C*‖h.U‖ + C*‖ε • h.K‖ + C*(J*‖h.V‖)) :=
      mul_le_mul_of_nonneg_left hRle hW
    _ = C*(m^power α*‖h.U‖) + C*(m^power α*‖ε • h.K‖) +
      C*(m^power α*(J*‖h.V‖)) := by ring
    _ ≤ C*S + C*S + C*S := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hvU hW).trans hstrong) hC)
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hvK hW).trans hstrong) hC))
      (mul_le_mul_of_nonneg_left hVV hC)
    _ = _ := by ring
  have hz : m ^ power α * (Real.sqrt m * Z) ≤ U :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmJ) hZ) hW).trans hweight
  have hw : m ^ (power α - 1/2) * (Real.sqrt m * ‖R‖) ≤ 3*C*S := by
    rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hm,
      show power α - 1/2 + 1/2 = power α by ring]
    exact hWE
  simpa only [show (1/2 : ℝ)-1 = -(1/2 : ℝ) by norm_num] using
    (weak_pair_shift hm le_rfl hZ (norm_nonneg R) hU hz hw)


end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.projectedLower_amplitude

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_projected_lower_pair
