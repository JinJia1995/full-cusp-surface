import MHDFourCusp.EntranceMixedPairAssembly
import MHDFourCusp.TiltedPrimalPaidRate
import MHDFourCusp.TiltedRowData
import MHDFourCusp.RecoveryProductTerms

/-!
# Mixed projection in normalized variables

The composition constants are taken on the fixed normalized compact
set.  Conjugating the entire nonlinear remainder, not a separate
derivative of each physical coefficient, costs just one inverse
amplitude, regardless of the number of derivatives.
-/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 3800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open scoped ContDiff

theorem nonlinear_conjugate {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E →L[ℝ] F) (B : G →L[ℝ] H) (f : F → G) (z : Point → E)
    (x : Point) (α : Word) (ha : α ≠ []) (hz : ContDiffAt ℝ ∞ z x)
    (hf : ContDiffAt ℝ ∞ f (A (z x))) :
    nonlinear α (B ∘ f ∘ A) z x = B (nonlinear α f (A ∘ z) x) := by
  have hY : ContDiffAt ℝ ∞ (A ∘ z) x := A.contDiff.contDiffAt.comp x hz
  have hF : ContDiffAt ℝ ∞ (f ∘ A) (z x) := hf.comp _ A.contDiff.contDiffAt
  have hB : ContDiffAt ℝ ∞ (B ∘ f ∘ A) (z x) := B.contDiff.contDiffAt.comp _ hF
  have hJet : jet α ((B ∘ f ∘ A) ∘ z) x = B (jet α (f ∘ (A ∘ z)) x) :=
    jet_linear (hf.comp x hY) B α
  have hA : jet α (A ∘ z) x = A (jet α z x) := jet_linear hz A α
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp (z x) A.hasFDerivAt
  have he : fderiv ℝ (B ∘ f ∘ A) (z x) = B.comp ((fderiv ℝ f (A (z x))).comp A) :=
    (B.hasFDerivAt.comp (z x) hd).fderiv
  rw [chain hz hB ha, chain hY hf ha, hA, he, map_add] at hJet
  exact add_left_cancel hJet

theorem fixedVMap_bound {V : State} {P : ℝ} (hV : ‖V‖ ≤ P) :
    ‖fixedVMap V‖ ≤ 1 + P := by
  have hp := (norm_nonneg _).trans hV
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖w.1 - w.2 • V‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,add_mul,one_mul,mul_comm P]
  exact add_le_add (norm_fst_le w) (mul_le_mul (norm_snd_le w) hV (norm_nonneg _) (norm_nonneg _))

end MHDFourCusp.MHD.PressureWord.Recovery.Product

namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

theorem mixed_fixedV (r : d.Regular) : ‖fixedVMap (d.q.V d.p)‖ ≤ 1 + d.P :=
  fixedVMap_bound (r.physical.V.trans (mul_le_of_le_one_right
    (zero_le_one.trans r.physical.one) (pow_le_one₀ r.amp.le r.amp_le)))

theorem mixed_nonlinear_units (r : d.Regular) (α : Word) (ha : α ≠ []) :
    ‖nonlinear α (valueProjection d.q.e (d.q.V d.p)) d.z d.x‖ ≤
      (1+d.P) * ‖nonlinear α (ValueRate.rhs (symbols d.e)) d.zN d.x‖ := by
  let A := d.ε⁻¹ • inputUnits d.ε
  let B := (fixedVMap (d.q.V d.p)).comp (primalPairScale d.ε)
  let f := ValueRate.rhs (symbols d.e)
  have hA : LowerMatrix.normalized d.ε = A := funext (normalized_inputUnits d.ε r.amp.ne')
  have hF : valueProjection d.q.e (d.q.V d.p) = B ∘ f ∘ A := by
    funext z
    change fixedVMap (d.q.V d.p) (ValueRate.rhs (symbols d.q.e) z) =
      fixedVMap (d.q.V d.p) (primalPairScale d.ε (f (A z)))
    rw [r.units, primal_normalized_rhs d.e d.ε r.amp.ne', hA]
  have hN : d.zN = A ∘ d.z := by rw [zN,hA]
  have hf : ContDiffAt ℝ ∞ f (A (d.z d.x)) := by
    rw [← hA]
    exact ValueRate.rhs_smooth r.normalized.self_of_nhds
  rw [hF, nonlinear_conjugate A B f d.z d.x α ha r.state_smooth hf, ← hN]
  let y := nonlinear α f d.zN d.x
  exact ((fixedVMap (d.q.V d.p)).le_opNorm (primalPairScale d.ε y)).trans
    (mul_le_mul (d.mixed_fixedV r) (primal_pair_contraction d.ε r.amp.le r.amp_le y)
      (norm_nonneg _) ((norm_nonneg _).trans (d.mixed_fixedV r)))

/-- After pairing with the weak top test the charge is m^(-2/5).
All derivatives entering C are derivatives of the unscaled symbol. -/
theorem mixed_nonlinear_pair (r : d.Regular) {C Z U : ℝ}
    (hc : 0 ≤ C) (hC : Composition d.N d.N d.K d.U C (fderiv ℝ (ValueRate.rhs (symbols d.e))))
    {α : Word} (ha : α ≠ []) (hn : α.length ≤ d.N) (hp : 1 ≤ power α)
    (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hweight : d.m ^ power α * (Real.sqrt d.J * Z) ≤ U) :
    d.m ^ (2*power α) * (Z * ‖nonlinear α (valueProjection d.q.e (d.q.V d.p)) d.z d.x‖) ≤
      d.m ^ (-(2/5:ℝ)) * (U * ((1+d.P)*((2:ℝ)^d.N*(C*d.U)) / d.ε * d.S)) := by
  let T := d.S / (d.ε * Real.sqrt d.J)
  have hj : 0 < Real.sqrt d.J := Real.sqrt_pos_of_pos (r.lower.trans_le r.min)
  have hT : 0 ≤ T := div_nonneg d.S_nonneg (mul_nonneg r.amp.le hj.le)
  have hY : Tame d.N d.m T d.U d.zN d.x :=
    normalized_state_tame d.q d.F d.x d.N d.m d.ε d.U r.lower r.min r.spacing
      r.amp r.amp_le r.low_one r.state_smooth r.low_jets
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x r.state_smooth
  have hm := r.min.trans r.spacing
  have hf : Tame d.N d.m T C (fderiv ℝ (ValueRate.rhs (symbols d.e)) ∘ d.zN) d.x :=
    fun β hβ => hC r.lower hm hT hz r.center hY β hβ hβ
  have h := nonlinear_bound r.lower hm hT (zero_le_one.trans r.low_one) hc hY hf hn hp
  have hP := zero_le_one.trans r.physical.one
  have he := r.amp
  let R := nonlinear α (valueProjection d.q.e (d.q.V d.p)) d.z d.x
  have hR : d.m^(power α-3/5) * (Real.sqrt d.J * ‖R‖) ≤
      (1+d.P)*((2:ℝ)^d.N*(C*d.U)) / d.ε * d.S := by
    have h₀ := d.mixed_nonlinear_units r α ha
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hj.le)
      (Real.rpow_nonneg r.lower.le _)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h
      (show 0 ≤ Real.sqrt d.J * (1+d.P) by positivity)).trans_eq ?_)
    · ring
    · unfold T
      field_simp <;> ring
  simpa only [show (3/5:ℝ)-1 = -(2/5:ℝ) by norm_num] using
    weak_pair_shift r.lower r.min hZ (norm_nonneg R) hU hweight hR

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.nonlinear_conjugate
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.mixed_nonlinear_pair
