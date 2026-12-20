import CartesianSystem

/-!
# The change of clock on a Cartesian cylinder

A graph of terminal times can be made horizontal by setting
`t = (1 + d(y)) τ`. The spatial coordinates stay fixed. Here we
differentiate this map, compute its effect on the first order system
and transport the initial trace, periodicity and regularity.
The field takes values in the original state space throughout.
-/

namespace Cusp.FullCurrent

open Cartesian Set
open scoped ContDiff Topology

noncomputable section

abbrev Plane := Fin 2 → ℝ

/-- Read the two transverse coordinates of a spacetime point. -/
def transverse : Space 2 →L[ℝ] Plane :=
  ContinuousLinearMap.pi (φ := fun _ : Fin 2 => ℝ)
    (fun i => ContinuousLinearMap.proj (some i.succ))

theorem transverse_apply (x : Space 2) (i : Fin 2) :
    transverse x i = x (some i.succ) := rfl

@[simp] theorem transverse_et : transverse (e none) = 0 := by
  funext i
  simp [transverse_apply, e, Pi.single_apply]

@[simp] theorem transverse_ex : transverse (e (some 0)) = 0 := by
  funext i
  simp [transverse_apply, e, Pi.single_apply]

@[simp] theorem transverse_ey (i : Fin 2) :
    transverse (e (some i.succ)) = Pi.single i 1 := by
  funext j
  simp [transverse_apply, e, Pi.single_apply]

@[simp] theorem time_et : time 2 (e none) = 1 := by
  simp [time, e]

@[simp] theorem time_spatial (j : Fin 3) : time 2 (e (some j)) = 0 := by
  simp [time, e]

/-- The derivative of physical time with respect to the new time. -/
def lapse (d : Plane → ℝ) (x : Space 2) : ℝ := 1 + d (transverse x)

/-- The two derivatives of physical time at fixed new time. -/
def slope (d : Plane → ℝ) (x : Space 2) (i : Fin 2) : ℝ :=
  time 2 x * fderiv ℝ d (transverse x) (Pi.single i 1)

/-- Input coordinates are (τ,x,y). -/
def toPhysical (d : Plane → ℝ) (x : Space 2) : Space 2 :=
  x + (time 2 x * d (transverse x)) • e none

/-- Input coordinates are (t,x,y). -/
def toTilt (d : Plane → ℝ) (x : Space 2) : Space 2 :=
  x - (time 2 x / lapse d x * d (transverse x)) • e none

variable {d : Plane → ℝ} {x : Space 2}

@[simp] theorem transverse_physical (d : Plane → ℝ) (x : Space 2) :
    transverse (toPhysical d x) = transverse x := by
  simp [toPhysical]

@[simp] theorem transverse_tilt (d : Plane → ℝ) (x : Space 2) :
    transverse (toTilt d x) = transverse x := by
  simp [toTilt]

@[simp] theorem lapse_physical (d : Plane → ℝ) (x : Space 2) :
    lapse d (toPhysical d x) = lapse d x := by
  simp [lapse]

@[simp] theorem lapse_tilt (d : Plane → ℝ) (x : Space 2) :
    lapse d (toTilt d x) = lapse d x := by
  simp [lapse]

@[simp] theorem longitudinal_physical (d : Plane → ℝ) (x : Space 2) :
    longitudinal 2 (toPhysical d x) = longitudinal 2 x := by
  simp [toPhysical, longitudinal, e]

@[simp] theorem longitudinal_tilt (d : Plane → ℝ) (x : Space 2) :
    longitudinal 2 (toTilt d x) = longitudinal 2 x := by
  simp [toTilt, longitudinal, e]

theorem time_physical (d : Plane → ℝ) (x : Space 2) :
    time 2 (toPhysical d x) = lapse d x * time 2 x := by
  simp [toPhysical, lapse]
  ring

theorem time_tilt (h : lapse d x ≠ 0) :
    time 2 (toTilt d x) = time 2 x / lapse d x := by
  simp only [toTilt, map_sub, map_smul, smul_eq_mul, time_et, mul_one]
  rw [sub_eq_iff_eq_add, ← mul_one (time 2 x / lapse d x), mul_assoc, one_mul,
    ← mul_add, ← lapse, div_mul_cancel₀ _ h]

theorem tilt_physical (h : lapse d x ≠ 0) : toTilt d (toPhysical d x) = x := by
  rw [toTilt, time_physical, lapse_physical, transverse_physical, mul_div_cancel_left₀ _ h]
  exact add_sub_cancel_right _ _

theorem physical_tilt (h : lapse d x ≠ 0) : toPhysical d (toTilt d x) = x := by
  rw [toPhysical, time_tilt h, transverse_tilt]
  exact sub_add_cancel _ _

theorem physical_initial (d : Plane → ℝ) (ht : time 2 x = 0) : toPhysical d x = x := by
  simp [toPhysical, ht]

theorem tilt_initial (d : Plane → ℝ) (ht : time 2 x = 0) : toTilt d x = x := by
  simp [toTilt, ht]

theorem physical_contDiffAt {r : WithTop ℕ∞} (hd : ContDiffAt ℝ r d (transverse x)) :
    ContDiffAt ℝ r (toPhysical d) x :=
  contDiffAt_id.add ((time 2).contDiff.contDiffAt.mul
    (hd.comp x transverse.contDiff.contDiffAt) |>.smul contDiffAt_const)

theorem tilt_contDiffAt {r : WithTop ℕ∞} (hd : ContDiffAt ℝ r d (transverse x))
    (h : lapse d x ≠ 0) : ContDiffAt ℝ r (toTilt d) x := by
  have hc := hd.comp x transverse.contDiff.contDiffAt
  have hl : ContDiffAt ℝ r (lapse d) x := contDiffAt_const.add hc
  exact contDiffAt_id.sub
    ((((time 2).contDiff.contDiffAt.div hl h).mul hc).smul contDiffAt_const)

/-! ## Differential of the forward coordinate change -/

def jacobian (d : Plane → ℝ) (x : Space 2) : Space 2 →L[ℝ] Space 2 :=
  ContinuousLinearMap.id ℝ (Space 2) +
    (time 2 x • ((fderiv ℝ d (transverse x)).comp transverse) +
      d (transverse x) • time 2).smulRight (e none)

theorem physical_deriv (hd : DifferentiableAt ℝ d (transverse x)) :
    HasFDerivAt (toPhysical d) (jacobian d x) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).add
    (((time 2).hasFDerivAt.mul (hd.hasFDerivAt.comp x transverse.hasFDerivAt)).smul_const (e none))

theorem jacobian_time (d : Plane → ℝ) (x : Space 2) :
    jacobian d x (e none) = lapse d x • e none := by
  simp [jacobian, lapse, add_smul]

theorem jacobian_longitudinal (d : Plane → ℝ) (x : Space 2) :
    jacobian d x (e (some 0)) = e (some 0) := by
  simp [jacobian]

theorem jacobian_transverse (d : Plane → ℝ) (x : Space 2) (i : Fin 2) :
    jacobian d x (e (some i.succ)) = e (some i.succ) + slope d x i • e none := by
  simp [jacobian, slope]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Space 2 → E} {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}

theorem pull_deriv (hd : DifferentiableAt ℝ d (transverse x))
    (hU : DifferentiableAt ℝ U (toPhysical d x)) :
    fderiv ℝ (U ∘ toPhysical d) x =
      (fderiv ℝ U (toPhysical d x)).comp (jacobian d x) :=
  (hU.hasFDerivAt.comp x (physical_deriv hd)).fderiv

theorem pull_time (hd : DifferentiableAt ℝ d (transverse x))
    (hU : DifferentiableAt ℝ U (toPhysical d x)) :
    fderiv ℝ (U ∘ toPhysical d) x (e none) =
      lapse d x • fderiv ℝ U (toPhysical d x) (e none) := by
  rw [pull_deriv hd hU, ContinuousLinearMap.comp_apply, jacobian_time, map_smul]

theorem pull_longitudinal (hd : DifferentiableAt ℝ d (transverse x))
    (hU : DifferentiableAt ℝ U (toPhysical d x)) :
    fderiv ℝ (U ∘ toPhysical d) x (e (some 0)) =
      fderiv ℝ U (toPhysical d x) (e (some 0)) := by
  rw [pull_deriv hd hU, ContinuousLinearMap.comp_apply, jacobian_longitudinal]

theorem pull_transverse (hd : DifferentiableAt ℝ d (transverse x))
    (hU : DifferentiableAt ℝ U (toPhysical d x)) (i : Fin 2) :
    fderiv ℝ (U ∘ toPhysical d) x (e (some i.succ)) =
      fderiv ℝ U (toPhysical d x) (e (some i.succ)) +
        slope d x i • fderiv ℝ U (toPhysical d x) (e none) := by
  rw [pull_deriv hd hU, ContinuousLinearMap.comp_apply, jacobian_transverse, map_add, map_smul]

/-! ## The system and its normalization -/

/-- The first term includes the full tilted time matrix.
This form of the equation makes sense even before inversion. -/
def tiltedResidual (d : Plane → ℝ) (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (V : Space 2 → E) (x : Space 2) : E :=
  (fderiv ℝ V x (e none) - ∑ i, slope d x i • D i (V x) (fderiv ℝ V x (e none))) +
    lapse d x • (A (V x) (fderiv ℝ V x (e (some 0))) +
      ∑ i, D i (V x) (fderiv ℝ V x (e (some i.succ))))

def tiltedEquation (d : Plane → ℝ) (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (V : Space 2 → E) (x : Space 2) : Prop :=
  tiltedResidual d A D V x = 0

/-- The slope terms cancel in the residual before the equation is used. -/
theorem pull_residual (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (hd : DifferentiableAt ℝ d (transverse x))
    (hU : DifferentiableAt ℝ U (toPhysical d x)) :
    tiltedResidual d A D (U ∘ toPhysical d) x =
      lapse d x • (fderiv ℝ U (toPhysical d x) (e none) +
        A (U (toPhysical d x)) (fderiv ℝ U (toPhysical d x) (e (some 0))) +
        ∑ i, D i (U (toPhysical d x)) (fderiv ℝ U (toPhysical d x) (e (some i.succ)))) := by
  simp only [tiltedResidual, pull_time hd hU, pull_longitudinal hd hU, pull_transverse hd hU,
    Function.comp_apply, map_smul, map_add, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  conv_lhs =>
    arg 1
    arg 2
    enter [2, i]
    rw [smul_comm]
  abel

theorem pull_equation_iff (hd : DifferentiableAt ℝ d (transverse x))
    (h : lapse d x ≠ 0) (hU : DifferentiableAt ℝ U (toPhysical d x)) :
    tiltedEquation d A D (U ∘ toPhysical d) x ↔ equation A D U (toPhysical d x) := by
  rw [tiltedEquation, pull_residual A D hd hU, smul_eq_zero, or_iff_right h]
  rfl

/-- For a fixed point in spacetime these are maps on the state space.
In particular the normalizing matrix depends on the state. -/
def timeMatrix (d : Plane → ℝ) (D : Fin 2 → E → E →L[ℝ] E) (x : Space 2)
    (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ∑ i, slope d x i • D i u

def normalized (d : Plane → ℝ) (D : Fin 2 → E → E →L[ℝ] E) (x : Space 2)
    (B : E → E →L[ℝ] E) (u : E) : E →L[ℝ] E :=
  (timeMatrix d D x u).inverse.comp (lapse d x • B u)

theorem timeMatrix_apply (d : Plane → ℝ) (D : Fin 2 → E → E →L[ℝ] E) (x : Space 2)
    (u v : E) : timeMatrix d D x u v = v - ∑ i, slope d x i • D i u v := by
  simp [timeMatrix, ContinuousLinearMap.sum_apply]

theorem normalized_equation_iff (hi : (timeMatrix d D x (V x)).IsInvertible) :
    equation (normalized d D x A) (fun i => normalized d D x (D i)) V x ↔
      tiltedEquation d A D V x := by
  rw [equation, tiltedEquation, tiltedResidual, ← timeMatrix_apply, add_assoc]
  simp only [normalized, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ← map_sum, ← map_add, ← Finset.smul_sum, ← smul_add]
  rw [add_eq_zero_iff_neg_eq, eq_comm, hi.inverse_apply_eq, map_neg, eq_comm,
    add_eq_zero_iff_neg_eq]

/-! ## Returning to physical time

The change of coordinates only needs to be invertible near the point of
differentiation. No extension of a solution through a terminal graph is used.
-/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem tilted_germ (V : Space 2 → E) (hd : ContinuousAt d (transverse x))
    (h : lapse d x ≠ 0) :
    ((V ∘ toTilt d) ∘ toPhysical d) =ᶠ[𝓝 x] V := by
  have hl : ContinuousAt (lapse d) x :=
    continuousAt_const.add (hd.comp transverse.continuous.continuousAt)
  exact (hl.eventually_ne h).mono fun z hz => congrArg V (tilt_physical hz)

private theorem push_aux (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) :
    DifferentiableAt ℝ d (transverse (toTilt d x)) ∧ lapse d (toTilt d x) ≠ 0 ∧
    DifferentiableAt ℝ (V ∘ toTilt d) (toPhysical d (toTilt d x)) := by
  rw [transverse_tilt, lapse_tilt, physical_tilt h]
  exact ⟨hd.differentiableAt le_rfl, h,
    hV.comp x ((tilt_contDiffAt hd h).differentiableAt le_rfl)⟩

theorem push_deriv (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) :
    fderiv ℝ V (toTilt d x) =
      (fderiv ℝ (V ∘ toTilt d) x).comp (jacobian d (toTilt d x)) := by
  obtain ⟨h₁,h₂,h₃⟩ := push_aux hd h hV
  have eq := pull_deriv h₁ h₃
  rw [(tilted_germ V h₁.continuousAt h₂).fderiv_eq, physical_tilt h] at eq
  exact eq

theorem push_time (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) :
    fderiv ℝ (V ∘ toTilt d) x (e none) =
      (lapse d x)⁻¹ • fderiv ℝ V (toTilt d x) (e none) := by
  rw [push_deriv hd h hV, ContinuousLinearMap.comp_apply, jacobian_time, lapse_tilt,
    map_smul, inv_smul_smul₀ h]

/-- Longitudinal derivatives are unchanged, including near a time of blowup. -/
theorem push_longitudinal (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) :
    fderiv ℝ (V ∘ toTilt d) x (e (some 0)) =
      fderiv ℝ V (toTilt d x) (e (some 0)) := by
  rw [push_deriv hd h hV, ContinuousLinearMap.comp_apply, jacobian_longitudinal]

theorem push_transverse (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) (i : Fin 2) :
    fderiv ℝ (V ∘ toTilt d) x (e (some i.succ)) =
      fderiv ℝ V (toTilt d x) (e (some i.succ)) -
        slope d (toTilt d x) i • fderiv ℝ (V ∘ toTilt d) x (e none) := by
  rw [push_deriv hd h hV, ContinuousLinearMap.comp_apply, jacobian_transverse,
    map_add, map_smul, add_sub_cancel_right]

theorem push_equation_iff (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x)) :
    equation A D (V ∘ toTilt d) x ↔ tiltedEquation d A D V (toTilt d x) := by
  obtain ⟨h₁,h₂,h₃⟩ := push_aux hd h hV
  have eq := pull_equation_iff (A := A) (D := D) h₁ h₂ h₃
  have germ := tilted_germ V h₁.continuousAt h₂
  unfold tiltedEquation tiltedResidual at eq
  rw [germ.fderiv_eq, germ.eq_of_nhds, physical_tilt h] at eq
  exact eq.symm

theorem push_normalized_iff (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (hV : DifferentiableAt ℝ V (toTilt d x))
    (hi : (timeMatrix d D (toTilt d x) (V (toTilt d x))).IsInvertible) :
    equation A D (V ∘ toTilt d) x ↔
      equation (normalized d D (toTilt d x) A)
        (fun i => normalized d D (toTilt d x) (D i)) V (toTilt d x) :=
  (push_equation_iff hd h hV).trans (normalized_equation_iff hi).symm

/-! ## The initial slice and the graph of terminal times -/

variable {p T : ℝ} {i : Fin 2}

theorem physical_step (hd : Function.Periodic d (p • (Pi.single i 1 : Plane))) (x : Space 2) :
    toPhysical d (x + p • e (some i.succ)) =
      toPhysical d x + p • e (some i.succ) := by
  simp [toPhysical, hd (transverse x), add_right_comm]

theorem tilt_step (hd : Function.Periodic d (p • (Pi.single i 1 : Plane))) (x : Space 2) :
    toTilt d (x + p • e (some i.succ)) =
      toTilt d x + p • e (some i.succ) := by
  simp [toTilt, lapse, hd (transverse x), sub_add_eq_add_sub]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem push_periodic (hd : Function.Periodic d (p • (Pi.single i 1 : Plane)))
    (hV : Function.Periodic V (p • e (some i.succ))) :
    Function.Periodic (V ∘ toTilt d) (p • e (some i.succ)) := by
  intro x
  rw [Function.comp_apply, tilt_step hd]
  exact hV _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pull_periodic (hd : Function.Periodic d (p • (Pi.single i 1 : Plane)))
    (hU : Function.Periodic U (p • e (some i.succ))) :
    Function.Periodic (U ∘ toPhysical d) (p • e (some i.succ)) := by
  intro x
  rw [Function.comp_apply, physical_step hd]
  exact hU _

theorem time_tilt_mem (h : 0 < lapse d x) :
    time 2 (toTilt d x) ∈ Ico 0 T ↔ time 2 x ∈ Ico 0 (lapse d x * T) := by
  rw [time_tilt h.ne', mem_Ico, mem_Ico, le_div_iff₀ h, div_lt_iff₀ h, zero_mul, mul_comm T]

theorem time_physical_mem (h : 0 < lapse d x) :
    time 2 (toPhysical d x) ∈ Ico 0 (lapse d (toPhysical d x) * T) ↔
      time 2 x ∈ Ico 0 T := by
  rw [← time_tilt_mem (show 0 < lapse d (toPhysical d x) by rwa [lapse_physical]),
    tilt_physical h.ne']

variable {Ω : Set E} {r : WithTop ℕ∞} {g : Space 2 → E} {period : Fin 2 → ℝ}

/-- A tilted solution up to a constant time gives a physical solution
under the entire corresponding graph. The regularity index may be one
or infinity. The slope and the new time coefficient are evaluated at
the tilted point. -/
theorem push_solution (hr : 1 ≤ r) (hd : ContDiff ℝ r d)
    (hpos : ∀ y, 0 < 1 + d y)
    (hper : ∀ i, Function.Periodic d (period i • (Pi.single i 1 : Plane)))
    (trace : ∀ x, time 2 x = 0 → V x = g x)
    (per : ∀ i, Function.Periodic V (period i • e (some i.succ)))
    (sol : ∀ z, time 2 z ∈ Ico 0 T →
      V z ∈ Ω ∧ ContDiffAt ℝ r V z ∧ tiltedEquation d A D V z) :
    (∀ x, time 2 x = 0 → (V ∘ toTilt d) x = g x) ∧
    (∀ i, Function.Periodic (V ∘ toTilt d) (period i • e (some i.succ))) ∧
    ∀ x, time 2 x ∈ Ico 0 (lapse d x * T) →
      (V ∘ toTilt d) x ∈ Ω ∧ ContDiffAt ℝ r (V ∘ toTilt d) x ∧
        equation A D (V ∘ toTilt d) x := by
  refine ⟨fun x h => ?_, fun i => push_periodic (hper i) (per i), fun x ht => ?_⟩
  · rw [Function.comp_apply, tilt_initial d h, trace x h]
  · have hp : 0 < lapse d x := hpos _
    obtain ⟨hΩ, hv, heq⟩ := sol _ ((time_tilt_mem hp).mpr ht)
    exact ⟨hΩ, hv.comp x (tilt_contDiffAt hd.contDiffAt hp.ne'),
      (push_equation_iff (hd.contDiffAt.of_le hr) hp.ne' (hv.differentiableAt hr)).mpr heq⟩

/-- In the other direction the physical equation on a graph yields the
tilted system on a fixed time interval with the very same initial data. -/
theorem pull_solution (hr : 1 ≤ r) (hd : ContDiff ℝ r d)
    (hpos : ∀ y, 0 < 1 + d y)
    (hper : ∀ i, Function.Periodic d (period i • (Pi.single i 1 : Plane)))
    (trace : ∀ x, time 2 x = 0 → U x = g x)
    (per : ∀ i, Function.Periodic U (period i • e (some i.succ)))
    (sol : ∀ x, time 2 x ∈ Ico 0 (lapse d x * T) →
      U x ∈ Ω ∧ ContDiffAt ℝ r U x ∧ equation A D U x) :
    (∀ z, time 2 z = 0 → (U ∘ toPhysical d) z = g z) ∧
    (∀ i, Function.Periodic (U ∘ toPhysical d) (period i • e (some i.succ))) ∧
    ∀ z, time 2 z ∈ Ico 0 T →
      (U ∘ toPhysical d) z ∈ Ω ∧ ContDiffAt ℝ r (U ∘ toPhysical d) z ∧
        tiltedEquation d A D (U ∘ toPhysical d) z := by
  refine ⟨fun z h => ?_, fun i => pull_periodic (hper i) (per i), fun z ht => ?_⟩
  · rw [Function.comp_apply, physical_initial d h, trace z h]
  · have hp : 0 < lapse d z := hpos _
    obtain ⟨hΩ, hu, heq⟩ := sol _ ((time_physical_mem hp).mpr ht)
    exact ⟨hΩ, hu.comp z (physical_contDiffAt hd.contDiffAt),
      (pull_equation_iff (hd.contDiffAt.differentiableAt hr) hp.ne'
        (hu.differentiableAt hr)).mpr heq⟩

end

end Cusp.FullCurrent
#print axioms Cusp.FullCurrent.pull_residual
#print axioms Cusp.FullCurrent.push_longitudinal
#print axioms Cusp.FullCurrent.push_normalized_iff
#print axioms Cusp.FullCurrent.push_solution
#print axioms Cusp.FullCurrent.pull_solution
