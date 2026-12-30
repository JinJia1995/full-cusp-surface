import MHDFourCusp.TiltedRowData
import MHDFourCusp.TiltedInteriorStateTame

/-!
# The weakly measured native source

The transverse output is paired with a state measured in the
J-weighted norm. This permits using the full normalized state at
high orders. Its factor 1/(ε √J) is cancelled before summation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen D dy)
open Recovery.Product
open scoped ContDiff

theorem weak_time_input (q : Chart) (F : Point → Point) (x : Point)
    {α : Word} {i : Index} {N : ℕ} {m ε : ℝ}
    (hi : i ∈ α) (hN : α.length ≤ N)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let Y := fun y => ε • LowerMatrix.normalized ε (state q (F y))
    m ^ (power α + 3/10) * (Real.sqrt (q.J (F x)) *
      ‖timeMask (jet (α.erase i) (gradient Y) x)‖) ≤ pulledScaledSize q F ε N m x := by
  intro Y
  let β := none :: α.erase i
  have hβ : β.length ≤ N := (Recovery.removed hi rfl).1.le.trans hN
  have hY : Y = inputUnits ε ∘ state q ∘ F := by
    funext y
    change ε • LowerMatrix.normalized ε (state q (F y)) = inputUnits ε (state q (F y))
    rw [normalized_inputUnits ε he.ne',ContinuousLinearMap.smul_apply,smul_inv_smul₀ he.ne']
  have hs : ContDiffAt ℝ ∞ Y x := hY.symm ▸ (inputUnits ε).contDiff.contDiffAt.comp x hz
  have h₀ : ‖timeMask (jet (α.erase i) (gradient Y) x)‖ ≤ ‖jet β Y x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    cases j with
    | some j => simp [timeMask,Pi.single_apply]
    | none =>
      rw [timeMask,Pi.single_eq_same,jet_gradient hs,← jet_cons]
  have h₁ : ‖jet β Y x‖ ≤ ‖SmallDensity.scaled ε (pulledStateJet q F β x)‖ := by
    rw [hY]
    change ‖jet β (fun y => inputUnits ε ((state q ∘ F) y)) x‖ ≤ _
    rw [jet_linear hz]
    exact inputUnits_norm ε he.le he₁ _
  have h₂ := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin)
    hJ (by simp [β]) hβ).2
  have hi' := weaken hm (hmin.trans hJ) (shift_le hi none)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h₂
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₀.trans h₁)
    (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)).trans hi'

theorem weak_time_sum (A : Point → Grad Q →L[ℝ] Rows) (Y : Point → Q)
    (x : Point) (α : Word) (N : ℕ) (u C S : ℝ)
    (hN : α.length ≤ N) (hu : 0 ≤ u) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hop : ∀ i, ‖step i A x‖ ≤ C)
    (ht : ∀ i ∈ α, u * ‖timeMask (jet (α.erase i) (gradient Y) x)‖ ≤ S) :
    u * ‖remainingTime α A Y x‖ ≤ (N * C) * S := by
  let I := Finset.univ.erase (none : Index)
  let V := fun i => timeMask (jet (α.erase i) (gradient Y) x)
  change u * ‖∑ i ∈ I, α.count i • step i A x (V i)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hu).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ I, (α.count i : ℝ)*(C*S) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hm : i ∈ α
      · rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h₀ := ((step i A x).le_opNorm (V i)).trans
          (mul_le_mul_of_nonneg_right (hop i) (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left h₀ hu).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ht i hm) hC
      · simp [List.count_eq_zero_of_not_mem hm]
    _ ≤ ∑ i, (α.count i : ℝ)*(C*S) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (α.length : ℝ)*(C*S) := by rw [← Finset.sum_mul,Recovery.count_sum]
    _ ≤ (N:ℝ)*(C*S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (mul_nonneg hC hS)
    _ = _ := by ring

namespace NativeData
variable (d : NativeData)

def weakSourceCost := rowSourceCost (d.N-1) d.U d.CF d.CO d.P₀ d.Γ d.K₂ d.B
def weakSlotCost := (d.N : ℝ) * (d.K₂ * d.B)
def weakSource (α : Word) :=
  normalizedSource d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α d.ε
def weakTime (α : Word) :=
  remainingTime α (tiltedCoeff d.e ∘ d.θ) (fun y => d.ε • d.zN y) d.x

theorem weak_state_tame (h : d.Regular) :
    Tame (d.N-1) d.m (d.S / (d.ε * Real.sqrt d.J)) d.U d.zN d.x := by
  have ht := normalized_state_tame d.q d.F d.x d.N d.m d.ε d.U h.lower h.min h.spacing
    h.amp h.amp_le h.low_one h.state_smooth h.low_jets
  intro β hβ
  have hi := ht β (by omega)
  exact ⟨fun h₀ => hi.sup (by omega),hi.high⟩

theorem weak_source_bound (h : d.Regular) (α : Word) (hα : α ∈ d.I) :
    d.m ^ (power α + 3/10) * (Real.sqrt d.J * ‖d.weakSource α‖) ≤ d.weakSourceCost * d.S := by
  obtain ⟨hα₀,hα₁,_⟩ := d.orders hα
  let T := d.S / (d.ε * Real.sqrt d.J)
  have hj : 0 < Real.sqrt d.J := Real.sqrt_pos_of_pos (h.lower.trans_le h.min)
  have hT : 0 ≤ T := div_nonneg d.S_nonneg (mul_nonneg h.amp.le hj.le)
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hΓ : 0 ≤ d.Γ :=
    (norm_nonneg (jet [] (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) none)) d.x)).trans
        (h.branches none [] (by simp))
  have hb : d.m ^ power α * ‖d.weakSource α‖ ≤ d.weakSourceCost * (d.ε*T) :=
    row_source_bound d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α (d.N-1)
      h.lower (h.min.trans h.spacing) hT h.amp.le h.amp_le (zero_le_one.trans h.low_one)
      ((norm_nonneg (clockMaskCLM none)).trans (h.mask none)) hΓ
      ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
      ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
      hα₀ hα₁ h.clock_smooth h.lapse.ne' h.slope_smooth hz h.normalized.self_of_nhds
      h.center h.composition (d.weak_state_tame h) h.mask h.branches h.op_deriv
      (fun i _ => h.parameter_deriv i)
  have heq : d.ε * Real.sqrt d.J * T = d.S :=
    mul_div_cancel₀ _ (mul_pos h.amp hj).ne'
  apply weaken h.lower (h.min.trans h.spacing) (s := power α)
    (by linarith) (mul_nonneg hj.le (norm_nonneg _))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hb hj.le).trans_eq ?_
  conv_rhs => rw [← heq]
  ring

theorem weak_slot_bound (h : d.Regular) (α : Word) (hα : α ∈ d.I) :
    d.m ^ (power α + 3/10) * (Real.sqrt d.J * ‖d.weakTime α‖) ≤ d.weakSlotCost * d.S := by
  have hN := (d.orders hα).2.2
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hθ : ContDiffAt ℝ ∞ d.θ d.x :=
    hz.prodMk (h.clock_smooth.prodMk (contDiffAt_pi.mpr h.slope_smooth))
  have hC := mul_nonneg
    ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
    ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
  rw [← mul_assoc]
  apply weak_time_sum (tiltedCoeff d.e ∘ d.θ) _ d.x α d.N _ _ d.S hN
    (mul_nonneg (Real.rpow_nonneg h.lower.le _) (Real.sqrt_nonneg _)) hC d.S_nonneg
  · intro i
    exact row_step_bound d.e d.θ d.x i h.normalized.self_of_nhds h.lapse.ne'
      hθ h.op_deriv (h.parameter_deriv i)
  · intro i hi
    rw [mul_assoc]
    exact weak_time_input d.q d.F d.x hi hN h.lower h.min h.spacing h.amp h.amp_le h.state_smooth

end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
