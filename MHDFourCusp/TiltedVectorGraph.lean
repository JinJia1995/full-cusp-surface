import MHDFourCusp.TiltedVectorSystem
import SmoothLift
import MHDFourCusp.TiltedCutoffSlope

/-!
# Translation between the graph clock and physical time

The graph may have any height. In the translated coordinates the full graph
gradient is stationary. The cancellation in the physical equation takes
place before division by the time matrix.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set
open Divergence (Point Field dt dx spatial SolvesAt)
open scoped ContDiff

abbrev Space := Fin 3 → ℝ
abbrev clock := Cartesian.time 2

def event (t : ℝ) (x : Space) : Point := t • dt + Cartesian.spatial 2 x

@[simp] theorem clock_event (t : ℝ) (x : Space) : clock (event t x) = t := by
  change (t • dt + Cartesian.spatial 2 x) none = t
  simp [dt,Cartesian.e]

def grad (R : Space → ℝ) (x : Space) : Slope :=
  fun j => fderiv ℝ R x (Pi.single j 1)

theorem grad_smooth {R : Space → ℝ} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (grad R) := by
  apply contDiff_pi.mpr
  intro j
  exact (hR.fderiv_right (by simp)).clm_apply contDiff_const

/-- The cost of localizing the graph is paid by the relative height,
not by the absolute entrance coordinate. -/
theorem localized_slope (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) (x : Space)
    (hχ : DifferentiableAt ℝ χ (x 0)) (hh : DifferentiableAt ℝ h x)
    (hχ₀ : 0 ≤ χ (x 0)) (hχ₁ : χ (x 0) ≤ 1) :
    slopeSize (grad (TiltedCutoff.localized a χ h) x) ≤
      slopeSize (grad h x) + |h x| * |deriv χ (x 0)| :=
  TiltedCutoff.slope a χ h x hχ hh hχ₀ hχ₁

def shift (R : Space → ℝ) (z : Point) : Point := z + R (Cartesian.spaceProj 2 z) • dt

def decode (R : Space → ℝ) (F : Extended) : Field := extract F ∘ shift (-R)

def encode (R : Space → ℝ) (U : Field) (z : Point) : Aux :=
  Aug.pair (U (shift R z)) (embedSlope (grad R (Cartesian.spaceProj 2 z)))

variable {R : Space → ℝ} {F : Extended} {U : Field} {z : Point} {w : Aux}

@[simp] theorem shift_space (R : Space → ℝ) (z : Point) : Cartesian.spaceProj 2 (shift R z) = Cartesian.spaceProj 2 z := by
  simp [shift,Cartesian.spaceProj,dt,Cartesian.e]

@[simp] theorem shift_clock (R : Space → ℝ) (z : Point) :
    clock (shift R z) = clock z + R (Cartesian.spaceProj 2 z) := by
  change (z + R (Cartesian.spaceProj 2 z) • dt) none =
    z none + R (Cartesian.spaceProj 2 z)
  simp [dt,Cartesian.e]

@[simp] theorem shift_event (R : Space → ℝ) (t : ℝ) (x : Space) :
    shift R (event t x) = event (t + R x) x := by
  have h : Cartesian.spaceProj 2 (dt) = 0 := by
    funext j
    simp [Cartesian.spaceProj,dt,Cartesian.e]
  rw [shift,event,event,map_add,map_smul,h,smul_zero,zero_add,
    Cartesian.spaceProj_spatial,add_smul,add_right_comm]

@[simp] theorem shift_neg (R : Space → ℝ) (z : Point) : shift (-R) (shift R z) = z := by
  rw [shift,shift_space,shift,Pi.neg_apply,neg_smul,add_neg_cancel_right]

@[simp] theorem neg_shift (R : Space → ℝ) (z : Point) : shift R (shift (-R) z) = z := by
  simpa only [neg_neg] using shift_neg (-R) z

def HeightPeriods (R : Space → ℝ) : Prop :=
  ∀ i : Fin 2, Function.Periodic R ((2*Real.pi) • (Pi.single i.succ 1 : Space))

theorem shift_period {R : Space → ℝ} (hR : HeightPeriods R) (z : Point) (i : Fin 2) :
    shift R (z + (2*Real.pi) • dx i.succ) = shift R z + (2*Real.pi) • dx i.succ := by
  have hh : Cartesian.spaceProj 2 (dx i.succ) = Pi.single i.succ (1:ℝ) := by
    rw [show dx i.succ = Cartesian.e (some i.succ) from rfl,← Cartesian.spatial_single,
      Cartesian.spaceProj_spatial]
  have hvalue : R (Cartesian.spaceProj 2 z + (2*Real.pi) • (Pi.single i.succ (1 : ℝ) : Space)) =
      R (Cartesian.spaceProj 2 z) := hR i (Cartesian.spaceProj 2 z)
  simp only [shift,map_add,map_smul,hh,hvalue]
  rw [add_right_comm]

theorem event_of_point (z : Point) : event (clock z) (Cartesian.spaceProj 2 z) = z := by
  funext i
  cases i <;> simp [event,dt,Cartesian.e,Cartesian.time,Cartesian.spaceProj]

@[simp] theorem decode_shift (R : Space → ℝ) (F : Extended) (z : Point) :
    decode R F (shift R z) = extract F z := by simp [decode]

theorem decode_pull (R : Space → ℝ) (F : Extended) :
    decode R F ∘ shift R = extract F := funext (decode_shift R F)

theorem shift_smooth (hR : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (shift R) :=
  contDiff_id.add ((hR.comp (Cartesian.spaceProj 2).contDiff).smul contDiff_const)

theorem decode_smooth (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (decode R F) :=
  ((Aug.physical (E := State) (W := SlopeState)).contDiff.comp hF).comp (shift_smooth hR.neg)

theorem encode_smooth (hR : ContDiff ℝ ∞ R) (hU : ContDiffAt ℝ ∞ U (shift R z)) :
    ContDiffAt ℝ ∞ (encode R U) z :=
  (Aug.coords (E := State) (W := SlopeState)).symm.contDiff.contDiffAt.comp z
    ((hU.comp z (shift_smooth hR).contDiffAt).prodMk
      ((embedSlope.contDiff.comp ((grad_smooth hR).comp (Cartesian.spaceProj 2).contDiff)).contDiffAt))

theorem decode_periodic (R : Space → ℝ) (hR : HeightPeriods R)
    (hF : ∀ i : Fin 2, Function.Periodic F ((2*Real.pi) • dx i.succ)) :
    ∀ i : Fin 2, Function.Periodic (decode R F) ((2*Real.pi) • dx i.succ) := by
  have hN : HeightPeriods (-R) := fun i z => congrArg Neg.neg (hR i z)
  intro i z
  simp only [decode,extract,Function.comp_apply,shift_period hN]
  exact congrArg Aug.physical (hF i (shift (-R) z))

theorem shift_fderiv (hR : ContDiff ℝ ∞ R) (z a : Point) :
    fderiv ℝ (shift R) z a = a + (fderiv ℝ R (Cartesian.spaceProj 2 z)
      (Cartesian.spaceProj 2 a)) • dt := by
  have dh := ((hR.differentiable (by simp) (Cartesian.spaceProj 2 z)).hasFDerivAt.comp z
    (Cartesian.spaceProj 2).hasFDerivAt)
  have hg := (hasFDerivAt_id z).add (dh.smul_const dt)
  change HasFDerivAt (shift R) _ z at hg
  rw [hg.fderiv]
  rfl

theorem shift_deriv (hR : ContDiff ℝ ∞ R) (hU : DifferentiableAt ℝ U (shift R z))
    (a : Point) :
    fderiv ℝ (U ∘ shift R) z a = fderiv ℝ U (shift R z) a +
      (fderiv ℝ R (Cartesian.spaceProj 2 z) (Cartesian.spaceProj 2 a)) •
        fderiv ℝ U (shift R z) dt := by
  rw [(hU.hasFDerivAt.comp z ((shift_smooth hR).differentiable (by simp) z).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,shift_fderiv hR,map_add,map_smul]

private theorem proj_dt : Cartesian.spaceProj 2 dt = 0 := by
  funext j
  simp [Cartesian.spaceProj,dt,Cartesian.e]

private theorem proj_dx (j : Fin 3) :
    Cartesian.spaceProj 2 (dx j) = Pi.single j (1:ℝ) := by
  rw [show dx j = Cartesian.e (some j) from rfl,← Cartesian.spatial_single,
    Cartesian.spaceProj_spatial]

/-- Each of the three derivative corrections cancels against its
summand in the graph normal. No spatial derivative of the graph is
discarded. -/
theorem pull_residual (hR : ContDiff ℝ ∞ R) (hU : DifferentiableAt ℝ U (shift R z))
    (hp : Aug.physical w = U (shift R z)) (ha : tilt (Aug.passive w) = grad R (Cartesian.spaceProj 2 z)) :
    residual (U (shift R z)) (normal w (fderiv ℝ (U ∘ shift R) z dt))
      (spatial (U ∘ shift R) z) =
    residual (U (shift R z)) (fderiv ℝ U (shift R z) dt) (spatial U (shift R z)) := by
  simp only [normal_apply,hp,ha,residual,spatial,shift_deriv hR hU,proj_dt,proj_dx,
    map_zero,zero_smul,add_zero,grad,map_add,map_smul,Finset.sum_add_distrib]
  abel

theorem decode_solves (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F)
    (hz : F z ∈ domain) (he : Cartesian.equation op trans F z)
    (hs : frozen F z = embedSlope (grad R (Cartesian.spaceProj 2 z))) : SolvesAt (decode R F) (shift R z) := by
  have hu := (decode_smooth hR hF).differentiable (by simp) (shift R z)
  have hr := pull_residual (w := F z) hR hu (decode_shift R F z).symm (by change tilt (frozen F z) = _; rw [hs,tilt_embed])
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
    rw [pull_residual hR (hU.differentiableAt (by simp)) rfl (by simp [encode])]
    exact he.2
  · have hs := (grad_smooth hR).differentiable (by simp)
    have h := ((hs (Cartesian.spaceProj 2 z)).hasFDerivAt.comp z
      (Cartesian.spaceProj 2).hasFDerivAt).fderiv
    have he := (embedSlope.hasFDerivAt.comp z
      ((hs (Cartesian.spaceProj 2 z)).hasFDerivAt.comp z (Cartesian.spaceProj 2).hasFDerivAt)).fderiv
    change fderiv ℝ (embedSlope ∘ (grad R ∘ Cartesian.spaceProj 2)) z dt = 0
    rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,proj_dt,map_zero,map_zero]

private theorem linear_pi_eval (L : Space →L[ℝ] ℝ) (v : Space) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  have h : (∑ j, v j • (Pi.single j 1 : Space)) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  calc
    L v = L (∑ j, v j • (Pi.single j 1 : Space)) := congrArg L h.symm
    _ = _ := by simp [map_sum,map_smul,smul_eq_mul]

/-- The sum of the three physical slope components controls the
two-point slope in the actual spacetime supremum norm. -/
theorem height_slope {L : ℝ} (hL : 0 ≤ L) {R : Space → ℝ}
    (hR : Differentiable ℝ R) (hSlope : ∀ x, slopeSize (grad R x) ≤ L)
    (p q : Point) : R (Cartesian.spaceProj 2 p)-R (Cartesian.spaceProj 2 q) ≤ L*dist p q := by
  let X := Cartesian.spaceProj 2
  let F := R ∘ X
  have hf : Differentiable ℝ F := hR.comp X.differentiable
  have hb (z : Point) : ‖fderiv ℝ F z‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ hL
    intro w
    have h := (((hR (X z)).hasFDerivAt.comp z X.hasFDerivAt).fderiv)
    change ‖fderiv ℝ (R ∘ X) z w‖ ≤ L*‖w‖
    rw [h,ContinuousLinearMap.comp_apply,Real.norm_eq_abs,linear_pi_eval]
    have hc (j : Fin 3) : |X w j| ≤ ‖w‖ := by
      have hw := dist_le_pi_dist w 0 (some j)
      simpa only [dist_zero_right,Pi.zero_apply,Real.norm_eq_abs,X,Cartesian.spaceProj,
        ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply] using hw
    calc
      _ ≤ ∑ j, |X w j * (fderiv ℝ R (X z)) (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(fderiv ℝ R (X z)) (Pi.single j 1)| * ‖w‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,mul_comm |X w j|]
        exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
      _ = slopeSize (grad R (X z)) * ‖w‖ := by rw [← Finset.sum_mul]; rfl
      _ ≤ L * ‖w‖ := mul_le_mul_of_nonneg_right (hSlope _) (norm_nonneg _)
  have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ (Set.univ : Set Point)) => hf z) (fun z _ => hb z)
    (Set.mem_univ q) (Set.mem_univ p)
  change F p - F q ≤ L*dist p q
  rw [Real.norm_eq_abs,← dist_eq_norm] at hh
  exact (le_abs_self _).trans hh

/-- Every physical unit-time coordinate-bounded velocity crosses the
graph clock strictly. This is the transversality needed to attach a
genuinely y-dependent local solution to the covered prefix. -/
theorem straightened_clock_lower (R : Space → ℝ) {z v : Point}
    (hR : DifferentiableAt ℝ R (Cartesian.spaceProj 2 z))
    (hClock : clock v = 1) (hVel : ∀ j, |Cartesian.spaceProj 2 v j| ≤ 7/4)
    (hSlope : slopeSize (grad R (Cartesian.spaceProj 2 z)) ≤ 9/16) :
    1/64 ≤ fderiv ℝ (fun p => clock p - R (Cartesian.spaceProj 2 p)) z v := by
  let L := fderiv ℝ R (Cartesian.spaceProj 2 z)
  let u := Cartesian.spaceProj 2 v
  have dh := hR.hasFDerivAt.comp z (Cartesian.spaceProj 2).hasFDerivAt
  have ht := ((Cartesian.time 2).hasFDerivAt.sub dh).fderiv
  change 1/64 ≤ fderiv ℝ (fun x => (Cartesian.time 2) x -
    (R ∘ Cartesian.spaceProj 2) x) z v
  rw [ht,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,hClock]
  change 1/64 ≤ 1 - L u
  rw [linear_pi_eval]
  have h (j : Fin 3) :
      u j * L (Pi.single j 1) ≤ (7/4) * |L (Pi.single j 1)| := by
    calc
      _ ≤ |u j * L (Pi.single j 1)| := le_abs_self _
      _ = |u j| * |L (Pi.single j 1)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hVel j) (abs_nonneg _)
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => h j)
  rw [← Finset.mul_sum] at hh
  change (∑ j, |L (Pi.single j 1)|) ≤ 9/16 at hSlope
  linarith only [hh,hSlope]

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.decode_solves

#print axioms MHDFourCusp.MHD.GraphVector.straightened_clock_lower

#print axioms MHDFourCusp.MHD.GraphVector.height_slope
