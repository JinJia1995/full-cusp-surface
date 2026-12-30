import MHDFourCusp.PlaneBlock
import MHDFourCusp.PressureMultiplier
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The full interval of longitudinal magnetic backgrounds

The state space, symmetrizer, three symbols and four columns are the
physical ones. The closed neighborhood, speed bound and spectral bands
are fixed simultaneously for all fields in the initial test of Theorem 1.1.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Cusp.FullBoundary Set Filter Topology
open scoped ContDiff

def fields : Set ℝ := Icc 1 (Real.sqrt (21/20))

theorem mem_fields {b : ℝ} :
    b ∈ fields ↔ 0 < b ∧ 1 ≤ b^2 ∧ b^2 ≤ 21/20 := by
  constructor
  · rintro ⟨hl,hu⟩
    have hb : 0 < b := zero_lt_one.trans_le hl
    exact ⟨hb,by nlinarith only [hl],(Real.le_sqrt hb.le (by norm_num)).mp hu⟩
  · rintro ⟨hb,hl,hu⟩
    exact ⟨by nlinarith only [hb,hl],(Real.le_sqrt hb.le (by norm_num)).mpr hu⟩

theorem one_mem_fields : (1:ℝ) ∈ fields := by rw [mem_fields]; norm_num

def background (b : ℝ) : State := rest + (b-1) • EuclideanSpace.single (mag 0) 1

theorem background_smooth : ContDiff ℝ ∞ background :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

@[simp] theorem background_one : background 1 = rest := by simp [background]

@[simp] theorem background_p (b : ℝ) : background b p = 3/5 := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
    show p ≠ mag 0 by decide]

@[simp] theorem background_v (b : ℝ) (j : Fin 3) : background b (v j) = 0 := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
    show v j ≠ mag 0 by simp [v,mag]]

@[simp] theorem background_mag0 (b : ℝ) : background b (mag 0) = b := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]

@[simp] theorem background_mag1 (b : ℝ) : background b (mag 1) = 1 := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
    show mag 1 ≠ mag 0 by decide]

@[simp] theorem background_mag2 (b : ℝ) : background b (mag 2) = 0 := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
    show mag 2 ≠ mag 0 by decide]

@[simp] theorem background_S (b : ℝ) : background b S = Real.log (3/5) := by
  simp [background, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
    show S ≠ mag 0 by decide]

theorem background_plane (b : ℝ) : PlaneBlock.Plane b (background b) :=
  ⟨background_mag0 b, background_S b, background_v b 2, background_mag2 b⟩

@[simp] theorem background_rho (b : ℝ) : rho (background b) = 1 := by
  rw [PlaneBlock.rho_plane (background_plane b)]
  norm_num [gamma]

@[simp] theorem background_sound (b : ℝ) : sound (background b) = 1 := by
  norm_num [sound,gamma]

@[simp] theorem background_alfven (b : ℝ) : alfven (background b) = b^2 := by
  simp [alfven]

@[simp] theorem background_tang (b : ℝ) : tang (background b) = 1 := by
  simp [tang]

theorem background_oblique {b : ℝ} (hb : b ∈ fields) : background b ∈ oblique := by
  have hp := (mem_fields.mp hb).1
  exact ⟨by change 0 < background b p; norm_num,by rw [background_alfven]; positivity,
    by rw [background_tang]; norm_num⟩

theorem background_disc (b : ℝ) : disc (background b) = b^4+4 := by
  rw [disc, background_sound, background_alfven, background_tang]
  ring

theorem background_sqSpeed (i : Family) (b : ℝ) :
    sqSpeed i (background b) = (b^2+2+i.branch*Real.sqrt (b^4+4))/2 := by
  rw [sqSpeed, background_disc, background_sound, background_alfven, background_tang]
  ring

theorem background_speed (b : ℝ) : ConeSpeed.speed (background b) = Real.sqrt (b^2+2) := by
  unfold ConeSpeed.speed ConeSpeed.magneticSize
  rw [Fin.sum_univ_three,background_mag0,background_mag1,background_mag2,
    background_p,background_rho]
  congr 1
  unfold gamma
  ring

/-- At the upper endpoint the square of the cone bound has the exact
margin 1/80. This controls all three physical normal matrices. -/
theorem cone_margin {b : ℝ} (hb : b ∈ fields) (j : Fin 3) :
    PressureEnergy.axis (background b) j < 7/4 := by
  rw [PressureEnergy.axis,background_v,abs_zero,zero_add,background_speed,
    Real.sqrt_lt (by positivity : 0 ≤ b^2+2) (by norm_num : (0:ℝ) ≤ 7/4)]
  linarith only [(mem_fields.mp hb).2.2]

def lower (i : Family) : ℝ := if i.branch = 1 then 9/4 else 1/4
def upper (i : Family) : ℝ := if i.branch = 1 then 49/16 else 9/16

theorem background_band (i : Family) {b : ℝ} (hb : b ∈ fields) :
    sqSpeed i (background b) ∈ Ioo (lower i) (upper i) := by
  obtain ⟨_,hl,hu⟩ := mem_fields.mp hb
  have h₀ : 0 ≤ b^4+4 := by positivity
  have h₁ : 2 < Real.sqrt (b^4+4) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hp : 0 < b^4 := by
      rw [show b^4 = (b^2)^2 by ring]
      exact pow_pos (zero_lt_one.trans_le hl) 2
    linarith only [hp]
  have h₂ : Real.sqrt (b^4+4) < 23/10 := by
    rw [Real.sqrt_lt h₀ (by norm_num)]
    have h₄ : b^4 ≤ ((21:ℝ)/20)^2 := by
      rw [show b^4 = (b^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hu 2
    linarith only [h₄]
  rw [background_sqSpeed, mem_Ioo]
  rcases i.branch_cases with h|h <;> norm_num [lower, upper, h] <;>
    constructor <;> linarith only [hl,hu,h₁,h₂]

/-- The same open set works for all admissible values of b and retains
a margin from both branches of the Alfvén characteristic. -/
def zone : Set State := {u | u ∈ oblique ∧
    (∀ j, PressureEnergy.axis u j < 7/4) ∧ alfven u ∈ Ioo (7/8) (9/8) ∧
    (∀ i, sqSpeed i u ∈ Ioo (lower i) (upper i)) ∧ |u (v 0)| < 1/32}

theorem zone_open : IsOpen zone := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  obtain ⟨ho,hv,ha,hs,hx⟩ := hu
  have h₁ : ∀ᶠ y in 𝓝 u, ∀ j, PressureEnergy.axis y j < 7/4 := by
    apply eventually_all.mpr
    intro j
    exact ((coord_smooth (v j) u).continuousAt.abs.add
      (ConeSpeed.speed_continuous ho.1)).eventually_lt continuousAt_const (hv j)
  have h₂ : ∀ᶠ y in 𝓝 u, alfven y ∈ Ioo (7/8) (9/8) :=
    (alfven_smooth ho.1).continuousAt.eventually (isOpen_Ioo.mem_nhds ha)
  have h₃ : ∀ᶠ y in 𝓝 u, ∀ i, sqSpeed i y ∈ Ioo (lower i) (upper i) :=
    eventually_all.mpr fun i =>
      (sqSpeed_smooth i ho).continuousAt.eventually (isOpen_Ioo.mem_nhds (hs i))
  have h₄ : ∀ᶠ y in 𝓝 u, |y (v 0)| < 1/32 :=
    (coord_smooth (v 0) u).continuousAt.abs.eventually_lt continuousAt_const hx
  exact (show ∀ᶠ y in 𝓝 u, y ∈ oblique from oblique_open.mem_nhds ho).and
    (h₁.and (h₂.and (h₃.and h₄)))

theorem background_mem {b : ℝ} (hb : b ∈ fields) : background b ∈ zone := by
  refine ⟨background_oblique hb, cone_margin hb, ?_, fun i => background_band i hb, by norm_num⟩
  rw [background_alfven, mem_Ioo]
  obtain ⟨_,hl,hu⟩ := mem_fields.mp hb
  constructor <;> linarith only [hl,hu]

theorem backgrounds_compact : IsCompact (background '' fields) :=
  isCompact_Icc.image background_smooth.continuous

theorem uniform_zone :
    ∃ r > (0:ℝ), IsCompact (Metric.cthickening r (background '' fields)) ∧
      Metric.cthickening r (background '' fields) ⊆ zone ∧
      ∀ b ∈ fields, Metric.closedBall (background b) r ⊆ zone := by
  have hs : background '' fields ⊆ zone := by
    rintro _ ⟨b,hb,rfl⟩
    exact background_mem hb
  obtain ⟨r,hr,h⟩ := backgrounds_compact.exists_cthickening_subset_open zone_open hs
  exact ⟨r,hr,backgrounds_compact.cthickening,h,fun b hb =>
    (Metric.closedBall_subset_cthickening (mem_image_of_mem background hb) r).trans h⟩

theorem common_cone :
    ∃ r > (0:ℝ), ∀ b ∈ fields,
      Metric.closedBall (background b) r ⊆ zone ∧
      ∀ g : Cauchy.Datum,
        SpeedBound (Cauchy.problem (Metric.ball (background b) r) g) metric
          (Metric.ball (background b) r) (7/4) ∧
        ∀ u ∈ Metric.ball (background b) r,
          ∀ w ∈ (Cauchy.problem (Metric.ball (background b) r) g).B u, ‖w‖ ≤ 7/4 := by
  obtain ⟨r,hr,_,_,h⟩ := uniform_zone
  refine ⟨r,hr,?_⟩
  intro b hb
  have hz := h b hb
  have hz' : Metric.ball (background b) r ⊆ zone := Metric.ball_subset_closedBall.trans hz
  have hs : Metric.ball (background b) r ⊆ oblique := fun _ hu => (hz' hu).1
  refine ⟨hz,?_⟩
  intro g
  have hv := ConeSpeed.common_bound (M := 7/4) hs (fun _ hu => (hz' hu).2.1) g
  exact ⟨hv,fun _ hu _ hw => ConeSpeed.propagation_bound Metric.isOpen_ball hs
    (by norm_num : (1:ℝ) ≤ 7/4) hv hu hw⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.background_band
#print axioms MHDFourCusp.MHD.General.uniform_zone
#print axioms MHDFourCusp.MHD.General.common_cone
