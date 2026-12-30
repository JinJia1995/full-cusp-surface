import MHDFourCusp.PlaneStep
import MHDFourCusp.GraphTime

/-!
# Symmetric restart at a nonhorizontal graph

Set t = s + R(x). We store the slope h = R'(x) in the unused out-of-plane
velocity slot. Before evaluating any physical matrix we clear this slot.
The auxiliary time equation freezes h, and projection on the right of
the physical symbol removes its spatial derivative.

The new longitudinal matrix is (I-hA)⁻¹A with A the projected plane
matrix. The diagonal symmetrizer is unchanged. We work on an open set
which includes all slopes of modulus at most 1/2.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.GraphRestart
open Cusp PlaneBlock PlaneStep
open Set Filter
open scoped ContDiff Topology
noncomputable section

def axis : State := EuclideanSpace.single (v 2) 1

def decode : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State - (coord (v 2)).smulRight axis

def encode (u : State) (h : ℝ) : State := decode u + h • axis

theorem decode_eq (u : State) : decode u = u - u (v 2) • axis := rfl

@[simp] theorem axis_slot : axis (v 2) = 1 := by simp [axis,EuclideanSpace.single_apply]

@[simp] theorem decode_slot (u : State) : decode u (v 2) = 0 := by
  simp [decode_eq,PiLp.sub_apply,PiLp.smul_apply]

theorem decode_other (u : State) {i : Slot} (hi : i ≠ v 2) : decode u i = u i := by
  simp [decode_eq,PiLp.sub_apply,PiLp.smul_apply,axis,EuclideanSpace.single_apply,hi]

@[simp] theorem decode_axis : decode axis = 0 := by simp [decode_eq]
@[simp] theorem decode_twice (u : State) : decode (decode u) = decode u := by
  rw [decode_eq (decode u),decode_slot,zero_smul,sub_zero]

@[simp] theorem encode_slot (u : State) (h : ℝ) : encode u h (v 2) = h := by
  simp [encode,PiLp.add_apply,PiLp.smul_apply]

@[simp] theorem decode_encode (u : State) (h : ℝ) : decode (encode u h) = decode u := by
  simp [encode]

@[simp] theorem encode_decode (z : State) : encode (decode z) (z (v 2)) = z := by
  rw [encode,decode_twice,decode_eq,sub_add_cancel]

theorem decode_plane {b : ℝ} {u : State} (hu : Plane b u) : decode u = u := by
  rw [decode_eq,hu.2.2.1,zero_smul,sub_zero]

theorem decode_tangent {u : State} (hu : u ∈ tangent) : decode u = u := by
  rw [decode_eq,((mem_tangent u).mp hu).2.2.1,zero_smul,sub_zero]

theorem metric_decode (u : State) : metric (decode u) = metric u := by
  have hp : decode u p = u p := decode_other u (by decide)
  have hs : decode u S = u S := decode_other u (by decide)
  have hr : rho (decode u) = rho u := by rw [rho,rho,hp,hs]
  have w : weight (decode u) = weight u := by
    funext i
    rcases i with _|k|k <;> simp [weight,hp,hr]
  rw [metric,metric,w]

theorem project_axis : project axis = 0 := by
  apply PiLp.ext
  intro i
  rw [project_apply]
  by_cases hi : i = v 2
  · simp [hi,mask]
  · simp [axis,EuclideanSpace.single_apply,hi]

@[simp] theorem project_decode (u : State) : project (decode u) = project u := by
  rw [decode_eq,map_sub,map_smul,project_axis,smul_zero,sub_zero]

def safe := {u : State | u ∈ oblique ∧ |u (v 0)| + ConeSpeed.speed u < 7/4}
def domain := {z : State | decode z ∈ safe ∧ |z (v 2)| < 9/16}

theorem safe_open : IsOpen safe := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  exact (show ∀ᶠ y in 𝓝 u, y ∈ oblique from oblique_open.mem_nhds hu.1).and
    (((coord_smooth (v 0) u).continuousAt.abs.add (ConeSpeed.speed_continuous hu.1.1)).eventually_lt
      continuousAt_const hu.2)

theorem domain_open : IsOpen domain :=
  (safe_open.preimage decode.continuous).inter
    (isOpen_lt (coord (v 2)).continuous.abs continuous_const)

theorem domain_encode {u : State} {h b : ℝ} (hu : u ∈ safe) (pl : Plane b u)
    (hh : |h| ≤ 1/2) : encode u h ∈ domain := by
  unfold domain
  simp only [mem_setOf_eq,decode_encode,encode_slot,decode_plane pl]
  exact ⟨hu,by linarith⟩

theorem safe_ball : ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ safe := by
  obtain ⟨r,hr,hsub,hs⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  exact ⟨r,hr,fun u hu => ⟨hsub hu,hs u hu 0⟩⟩

theorem pressure {z : State} (hz : z ∈ domain) : z ∈ Ω := by
  change 0 < z p
  rw [← decode_other z (show p ≠ v 2 by decide)]
  exact hz.1.1.1

theorem project_energy {u : State} (hu : u ∈ Ω) (x : State) :
    metric u (project x) (project x) ≤ metric u x x := by
  have h := ConeSpeed.metric_nonneg hu (x-project x)
  simp only [map_sub,ContinuousLinearMap.sub_apply] at h
  rw [project_adj u x (project x), project_eq (project_tangent x)] at h ⊢
  rw [project_adj] at h
  linarith only [h]

theorem block_bound {u : State} (hu : u ∈ safe) (x : State) :
    |metric u (block u x) x| ≤ 7/4 * metric u x x := by
  change |metric u (project (longitudinal u (project x))) x| ≤ _
  rw [project_adj]
  exact (ConeSpeed.symbol_bound 0 hu.1.1 (project x)).trans
    (mul_le_mul hu.2.le (project_energy hu.1.1 x)
      (ConeSpeed.metric_nonneg hu.1.1 _) (by norm_num))

def A (z : State) := block (decode z)

def time (z : State) : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State - z (v 2) • A z

def op (z : State) : State →L[ℝ] State := (time z).inverse.comp (A z)

theorem time_apply (z x : State) : time z x = x - z (v 2) • A z x := rfl

variable {z : State}

theorem A_smooth (hz : z ∈ domain) : ContDiffAt ℝ ∞ A z :=
  (PlaneStep.symmetric.longitudinal (decode z) hz.1.1.1).comp z decode.contDiff.contDiffAt

theorem time_smooth (hz : z ∈ domain) : ContDiffAt ℝ ∞ time z :=
  contDiffAt_const.sub ((coord_smooth (v 2) z).smul (A_smooth hz))

theorem A_adj (hz : z ∈ domain) (x y : State) :
    metric z (A z x) y = metric z x (A z y) := by
  rw [← metric_decode z]
  exact PlaneStep.symmetric.adjA _ hz.1.1.1 _ _

theorem time_adj (hz : z ∈ domain) (x y : State) :
    metric z (time z x) y = metric z x (time z y) := by
  simp only [time_apply,map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,A_adj hz]

theorem time_lower (hz : z ∈ domain) (x : State) :
    1/64 * metric z x x ≤ metric z (time z x) x := by
  have h := block_bound hz.1 x
  rw [metric_decode] at h
  have he := mul_le_mul hz.2.le h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at he
  simp only [time_apply,map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,A]
  linarith only [(le_abs_self _).trans he]

theorem ker (hz : z ∈ domain) : LinearMap.ker (time z) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have l := time_lower hz x
  rw [hx,map_zero,ContinuousLinearMap.zero_apply] at l
  exact by_contra fun h => not_le_of_gt
    (mul_pos (by norm_num : (0:ℝ) < 1/64) (metric_pos (pressure hz) x h)) l

theorem invertible (hz : z ∈ domain) : (time z).IsInvertible := by
  have hi : Function.Injective (time z).toLinearMap := LinearMap.ker_eq_bot.mp (ker hz)
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective (time z) (ker hz) (LinearMap.range_eq_top.mpr hs),rfl⟩

theorem op_smooth (hz : z ∈ domain) : ContDiffAt ℝ ∞ op z :=
  ((invertible hz).contDiffAt_map_inverse.comp z (time_smooth hz)).clm_comp (A_smooth hz)

theorem time_op (hz : z ∈ domain) (x : State) : time z (op z x) = A z x :=
  ((invertible hz).inverse_apply_eq.mp (show (time z).inverse (A z x) = op z x from rfl)).symm

theorem op_time (hz : z ∈ domain) (x : State) : op z (time z x) = A z x := by
  apply (invertible hz).inverse_apply_eq.mpr
  rw [time_apply,time_apply,map_sub,map_smul]
  rfl

theorem op_adj (hz : z ∈ domain) (x y : State) :
    metric z (op z x) y = metric z x (op z y) := by
  have hi : Function.Injective (time z).toLinearMap := LinearMap.ker_eq_bot.mp (ker hz)
  have hs : Function.Surjective (time z) := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨w,rfl⟩ := hs y
  rw [← time_adj hz,time_op hz,op_time hz,A_adj hz]

def transverse (_ : Fin 2) (_ : State) : State →L[ℝ] State := 0

theorem symmetric : Branch.Symmetric op transverse metric domain where
  domain := domain_open
  metric := fun _ hz => (metric_smooth (pressure hz)).of_le (by simp)
  positive := fun _ hz => metric_pos (pressure hz)
  symmetry := fun z _ => metric_comm z
  longitudinal := fun _ hz => op_smooth hz
  transverse := fun _ _ _ => contDiffAt_const
  adjA := fun _ hz => op_adj hz
  adjD := by intro i u hu x y; simp [transverse]

theorem A_tangent (z x : State) : A z x ∈ tangent := project_tangent _

theorem op_tangent (hz : z ∈ domain) (x : State) : op z x ∈ tangent := by
  have he := time_op hz x
  rw [time_apply,sub_eq_iff_eq_add] at he
  rw [he]
  exact tangent.add_mem (A_tangent _ _) (tangent.smul_mem _ (A_tangent _ _))

theorem op_frozen (hz : z ∈ domain) (x : State) (i : Slot) (hi : mask i = 0) :
    op z x i = 0 := by
  have h := congrArg (coord i) (project_eq (op_tangent hz x))
  simpa only [coord_apply,project_apply,hi,zero_mul] using h.symm

theorem A_decode (z x : State) : A z (decode x) = A z x := by
  simp [A,block]

/-- The time equation in the augmented state forces the slope to be frozen.
There is no condition on its spatial derivative. -/
theorem equation_iff (hz : z ∈ domain) (a c : State) :
    a + op z c = 0 ↔ a (v 2) = 0 ∧
      time z (decode a) + A z (decode c) = 0 := by
  have eq : a + op z c = 0 ↔ time z a + A z c = 0 := by
    rw [← time_op hz c,← map_add]
    exact ⟨fun h => by rw [h,map_zero],fun h => LinearMap.ker_eq_bot'.mp (ker hz) _ h⟩
  rw [A_decode]
  constructor
  · intro h
    have ha := congrArg (coord (v 2)) h
    simp only [map_add,map_zero,coord_apply,op_frozen hz c _ (show mask (v 2) = 0 by
      simp [mask]),add_zero] at ha
    refine ⟨ha,?_⟩
    rw [decode_eq,ha,zero_smul,sub_zero]
    exact eq.mp h
  · rintro ⟨ha,h⟩
    rw [decode_eq,ha,zero_smul,sub_zero] at h
    exact eq.mpr h

theorem physical_iff {b : ℝ} (hz : z ∈ domain) (hp : Plane b (decode z))
    {a c : State} (ha : decode a ∈ tangent) (hc : decode c ∈ tangent) :
    a + op z c = 0 ↔ a (v 2) = 0 ∧
      GraphTime.time (z (v 2)) (decode z) (decode a) +
      longitudinal (decode z) (decode c) = 0 := by
  rw [equation_iff hz,time_apply,A,block_eq hp ha,block_eq hp hc,GraphTime.time_apply]

end
end MHDFourCusp.MHD.GraphRestart

