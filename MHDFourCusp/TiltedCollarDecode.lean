import MHDFourCusp.TiltedCollarScale
import MHDFourCusp.TiltedChartUniformClock

/-!
# Decoding the fixed local problem on a short physical cylinder

Use an integer dilation for space AND time. This preserves both the
MHD system and the original periods. No information about the original
trace on the spurious translated copies of the small cell is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Divergence (Field dt dx SolvesAt)
open PressureRows (D HasD)
open scoped ContDiff

variable {ε C : ℝ} {m L : ℕ} {v : Field} {o x : Point}

theorem integer_scale (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ ε^8/2 ≤ (L:ℝ)⁻¹ ∧ (L:ℝ)⁻¹ ≤ ε^8 := by
  have hε := he.1
  have hs : ε^8 ≤ 1 := pow_le_one₀ he.1.le he.2
  let L := ⌈(ε^8)⁻¹⌉₊
  have lower : (ε^8)⁻¹ ≤ (L:ℝ) := Nat.le_ceil _
  have upper : (L:ℝ) < (ε^8)⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
  have hL : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) lower
  refine ⟨L,hL,?_,?_⟩
  · rw [← one_div,le_div_iff₀ hL]
    have u := mul_lt_mul_of_pos_left upper (show 0 < ε^8 by positivity)
    rw [mul_add,mul_inv_cancel₀ (by positivity),mul_one] at u
    linarith
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) lower

def blow (o : Point) (L : ℕ) (x : Point) : Point := (L:ℝ) • (x-o)

theorem blow_smooth (o : Point) (L : ℕ) : ContDiff ℝ ∞ (blow o L) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem blow_shift (o : Point) (L : ℕ) {a : Point} (hp : Function.Periodic v a) :
    Function.Periodic (v ∘ blow o L) a := by
  intro z
  have eq : blow o L (z+a) = blow o L z + L • a := by
    rw [blow,blow,add_sub_right_comm,smul_add,Nat.cast_smul_eq_nsmul ℝ L a]
  simp only [Function.comp_apply,eq]
  exact hp.nsmul L _

theorem blow_solves (hv : DifferentiableAt ℝ v (blow o L x))
    (hs : SolvesAt v (blow o L x)) : SolvesAt (v ∘ blow o L) x := by
  have deriv (a : Point) :
      fderiv ℝ (v ∘ blow o L) x a = (L:ℝ) • fderiv ℝ v (blow o L x) a := by
    have hd : HasD x a id a := ⟨differentiableAt_id,by simp [D]⟩
    have inner : HasD x a (blow o L) ((L:ℝ) • a) :=
      ((HasD.const x a (L:ℝ)).smul (hd.sub (HasD.const x a o))).change (by simp)
    exact ((HasD.eval hv _).comp inner).value.trans (map_smul _ _ _)
  refine ⟨hs.1,?_⟩
  have hz := congrArg ((L:ℝ) • ·) hs.2
  simp only [Function.comp_apply,residual,Divergence.spatial,deriv,map_smul]
  simpa only [residual,Divergence.spatial,smul_add,Finset.smul_sum,smul_zero] using hz

def unitField (ε : ℝ) (v : Field) : Field := fun x => ε⁻¹ • (v x-MHD.rest)

theorem blow_word (hε : ε ≠ 0) (hv : ContDiff ℝ ∞ v) (o x : Point) (L : ℕ)
    (α : Word) :
    jet α (fun y => (v ∘ blow o L) y - MHD.rest) x =
      (ε * (L:ℝ)^α.length) • jet α (unitField ε v) (blow o L x) := by
  have h : ContDiff ℝ ∞ (unitField ε v) := contDiff_const.smul (hv.sub contDiff_const)
  have k : ContDiff ℝ ∞ (fun y => (v ∘ blow o L) y - MHD.rest) :=
    (hv.comp (blow_smooth o L)).sub contDiff_const
  have eq : (fun y => (1:ℝ) • ((v ∘ blow o L) (zoom x 1 y) - MHD.rest)) =
      fun y => ε • unitField ε v (zoom (blow o L x) L y) := by
    funext y
    simp [zoom,blow,unitField,hε,smul_inv_smul₀,add_sub_right_comm,smul_add]
  have lhs := zoom_word (k.contDiffAt (x := x)) 1 1 α
  rw [eq,zoom_word h.contDiffAt,one_pow,one_mul,one_smul] at lhs
  exact lhs.symm

def decodeCost (C : ℝ) (m : ℕ) := (C + ‖MHD.rest‖)*2^m

theorem decodeCost_nonneg (hc : 0 ≤ C) (m : ℕ) : 0 ≤ decodeCost C m := by
  unfold decodeCost; positivity

/-- The normalization amplitude a need not be the same as the small
parameter ε determining the physical length scale. -/
theorem blow_estimate_scaled {a : ℝ} (ha₀ : a ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (hL : 0 < (L:ℝ)) (scale : ε^8/2 ≤ (L:ℝ)⁻¹)
    (hv : ContDiff ℝ ∞ v) (hc : 0 ≤ C)
    (α : Word) (ha : α.length ≤ m)
    (paid : ‖jet α (unitField a v) (blow o L x)‖ ≤ C) :
    ‖jet α (v ∘ blow o L) x‖ ≤ decodeCost C m/ε^(8*α.length) := by
  have h₀ := ha₀.1
  have raw := blow_word h₀.ne' hv o x L α
  have b : ‖jet α (fun y => (v ∘ blow o L) y - MHD.rest) x‖ ≤
      (L:ℝ)^α.length * C := by
    rw [raw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) ha₀.2) paid
      (norm_nonneg _) (by positivity)
  by_cases hp : 0 < α.length
  · rw [Fiber.jet_sub_constant_of_pos _ _ _ hp] at b
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
    rw [pow_mul,mul_comm _ C,mul_assoc,← mul_pow]
    have scale' : (L:ℝ) * ε^8 ≤ 2 := by
      rw [← one_div,le_div_iff₀ hL] at scale
      linarith only [scale]
    exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
      ((pow_le_pow_left₀ (by positivity) scale' _).trans (pow_le_pow_right₀ (by norm_num) ha))
      (by positivity) (by positivity)
  have hn : α = [] := List.length_eq_zero_iff.mp (by omega)
  subst α
  change ‖(v ∘ blow o L) x - MHD.rest‖ ≤ (L:ℝ)^0 * C at b
  rw [pow_zero,one_mul] at b
  change ‖(v ∘ blow o L) x‖ ≤ decodeCost C m/ε^(8*0)
  rw [mul_zero,pow_zero,div_one]
  have low := norm_add_le ((v ∘ blow o L) x - MHD.rest) MHD.rest
  rw [sub_add_cancel] at low
  unfold decodeCost
  exact low.trans ((add_le_add b le_rfl).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

theorem blow_estimate (he : ε ∈ Ioc (0:ℝ) 1)
    (hL : 0 < (L:ℝ)) (scale : ε^8/2 ≤ (L:ℝ)⁻¹)
    (hv : ContDiff ℝ ∞ v) (hc : 0 ≤ C)
    (α : Word) (ha : α.length ≤ m)
    (paid : ‖jet α (unitField ε v) (blow o L x)‖ ≤ C) :
    ‖jet α (v ∘ blow o L) x‖ ≤ decodeCost C m/ε^(8*α.length) :=
  blow_estimate_scaled he he.1 hL scale hv hc α ha paid

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.blow_estimate
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.blow_solves
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.blow_estimate_scaled
