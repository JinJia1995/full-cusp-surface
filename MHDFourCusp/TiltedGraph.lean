import MHDFourCusp.TiltedSystem

/-!
# Translation between the graph clock and physical time

The graph may have any height. In the translated coordinates the scalar
slope is stationary. The cancellation in the physical equation takes
place before division by the time matrix.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set
open PressureRows (D HasD)
open Divergence (Field dt dx spatial SolvesAt)
open scoped ContDiff

def shift (R : ℝ → ℝ) (z : Point) : Point := z + R (axis z) • vec .t

def decode (R : ℝ → ℝ) (F : Extended) : Field := extract F ∘ shift (-R)

def encode (R : ℝ → ℝ) (U : Field) (z : Point) : Aux :=
  Aug.pair (U (shift R z)) (deriv R (axis z))

variable {R : ℝ → ℝ} {F : Extended} {U : Field} {z : Point} {w : Aux}

@[simp] theorem shift_axis (R : ℝ → ℝ) (z : Point) : axis (shift R z) = axis z := by
  simp [shift]

@[simp] theorem shift_clock (R : ℝ → ℝ) (z : Point) :
    clock (shift R z) = clock z + R (axis z) := by simp [shift]

@[simp] theorem shift_event (R : ℝ → ℝ) (t : ℝ) (x : Space) :
    shift R (event t x) = event (t + R (x 0)) x := by
  rw [shift,axis_event,event,event,add_smul,add_right_comm]

@[simp] theorem shift_neg (R : ℝ → ℝ) (z : Point) : shift (-R) (shift R z) = z := by
  rw [shift,shift_axis,shift,Pi.neg_apply,neg_smul,add_neg_cancel_right]

@[simp] theorem neg_shift (R : ℝ → ℝ) (z : Point) : shift R (shift (-R) z) = z := by
  simpa only [neg_neg] using shift_neg (-R) z

theorem shift_period (R : ℝ → ℝ) (z : Point) (s : ℝ) (i : Fin 2) :
    shift R (z + s • vec (.y i)) = shift R z + s • vec (.y i) := by
  simp only [shift,map_add,map_smul,axis_y,smul_zero,add_zero]
  rw [add_right_comm]

theorem event_of_point (z : Point) : event (clock z) (Cartesian.spaceProj 2 z) = z := by
  funext i
  cases i <;> simp [event,vec,Cartesian.e,clock,Cartesian.spaceProj]

@[simp] theorem decode_shift (R : ℝ → ℝ) (F : Extended) (z : Point) :
    decode R F (shift R z) = extract F z := by simp [decode]

theorem decode_pull (R : ℝ → ℝ) (F : Extended) :
    decode R F ∘ shift R = extract F := funext (decode_shift R F)

theorem shift_smooth (hR : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (shift R) :=
  contDiff_id.add ((hR.comp axis.contDiff).smul contDiff_const)

theorem decode_smooth (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (decode R F) :=
  ((Aug.physical (E := State) (W := ℝ)).contDiff.comp hF).comp (shift_smooth hR.neg)

theorem encode_smooth (hR : ContDiff ℝ ∞ R) (hU : ContDiffAt ℝ ∞ U (shift R z)) :
    ContDiffAt ℝ ∞ (encode R U) z :=
  (Aug.coords (E := State) (W := ℝ)).symm.contDiff.contDiffAt.comp z
    ((hU.comp z (shift_smooth hR).contDiffAt).prodMk
      (((contDiff_infty_iff_deriv.mp hR).2.comp axis.contDiff).contDiffAt))

theorem decode_periodic (R : ℝ → ℝ)
    (hF : ∀ i, Function.Periodic F (Cauchy.Native.ax.period i)) :
    periodic (decode R F) := by
  intro i z
  simp only [decode,extract,Function.comp_apply,shift_period]
  have h := hF i (shift (-R) z)
  rw [Cauchy.Native.ax, Cartesian.axes_period] at h
  exact congrArg Aug.physical h

theorem encode_periodic (R : ℝ → ℝ) (hU : periodic U) (i : Fin 2) :
    Function.Periodic (encode R U) (Cauchy.Native.period i • Cartesian.e (some i.succ)) := by
  intro z
  change encode R U (z + (2 * Real.pi) • vec (.y i)) = _
  simp only [encode,shift_period,map_add,map_smul,axis_y,smul_zero,add_zero,hU i (shift R z)]

theorem shift_D (hR : ContDiff ℝ ∞ R) (z a : Point) :
    HasD z a (shift R) (a + (axis a * deriv R (axis z)) • vec .t) := by
  have d : HasD z a (fun x => x) a := ⟨differentiableAt_id,by simp [D]⟩
  have h := chainD (lin z a axis) (hR.differentiable (by simp) (axis z))
  exact (d.add (h.smul (HasD.const z a (vec .t)))).change (by rw [smul_zero,add_zero])

theorem shift_deriv (hR : ContDiff ℝ ∞ R) (hU : DifferentiableAt ℝ U (shift R z))
    (a : Point) :
    fderiv ℝ (U ∘ shift R) z a = fderiv ℝ U (shift R z) a +
      (axis a * deriv R (axis z)) • fderiv ℝ U (shift R z) dt := by
  have h := ((HasD.eval hU _).comp (shift_D hR z a)).value
  simp only [D,map_add,map_smul] at h
  exact h

/-- The correction from the longitudinal derivative cancels the tilt
in the normal derivative. -/
theorem pull_residual (hR : ContDiff ℝ ∞ R) (hU : DifferentiableAt ℝ U (shift R z))
    (hp : Aug.physical w = U (shift R z)) (ha : Aug.passive w = deriv R (axis z)) :
    residual (U (shift R z)) (normal w (fderiv ℝ (U ∘ shift R) z dt))
      (spatial (U ∘ shift R) z) =
    residual (U (shift R z)) (fderiv ℝ U (shift R z) dt) (spatial U (shift R z)) := by
  have ht : axis dt = 0 := axis_t
  have hx : axis (dx 0) = 1 := axis_a
  have hy (i : Fin 2) : axis (dx i.succ) = 0 := axis_y i
  simp only [normal_apply,hp,ha,residual_split,spatial,shift_deriv hR hU,ht,hx,hy,
    zero_mul,one_mul,zero_smul,add_zero,map_add,map_smul]
  abel

theorem decode_solves (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F)
    (hz : F z ∈ domain) (he : Cartesian.equation op trans F z)
    (hs : frozen F z = deriv R (axis z)) : SolvesAt (decode R F) (shift R z) := by
  have hu := (decode_smooth hR hF).differentiable (by simp) (shift R z)
  have hr := pull_residual (w := F z) hR hu (decode_shift R F z).symm hs
  rw [decode_pull, decode_shift] at hr
  unfold SolvesAt
  rw [decode_shift, ← hr]
  exact ⟨hz.1, ((equation_iff (hF.differentiable (by simp) z) hz).mp he).1⟩

theorem encode_solves (hR : ContDiff ℝ ∞ R) (hU : ContDiffAt ℝ ∞ U (shift R z))
    (hz : encode R U z ∈ domain) (he : SolvesAt U (shift R z)) :
    Cartesian.equation op trans (encode R U) z := by
  apply (equation_iff ((encode_smooth hR hU).differentiableAt (by simp)) hz).mpr
  constructor
  · change residual (U (shift R z))
      (normal (encode R U z) (fderiv ℝ (U ∘ shift R) z dt))
      (spatial (U ∘ shift R) z) = 0
    rw [pull_residual hR (hU.differentiableAt (by simp)) rfl rfl]
    exact he.2
  · have hs := (contDiff_infty_iff_deriv.mp hR).2.differentiable (by simp)
    have h := (chainD (lin z dt axis) (hs _)).value
    rw [show axis dt = 0 from axis_t,zero_mul] at h
    exact h

end MHDFourCusp.MHD.GraphStep
