import MHDFourCusp.GeneralProfile
import MHDFourCusp.Linearized

/-!
# The first Taylor coefficient and its support for all admissible fields

The first coefficient solves the eight-dimensional frozen system. To
prove uniqueness we test the complementary magnetic, entropy and Alfvén
rows as well as the four magnetosonic rows. The pairwise support bounds
use one speed gap throughout the magnetic interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter CoefficientSupport
open scoped ContDiff Topology

def label (b : ℝ) (i : Family) : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - c b i • ContinuousLinearMap.fst ℝ ℝ ℝ

def ray (b : ℝ) (i : Family) (a t : ℝ) : ℝ × ℝ := (t,a+c b i*t)

def state (b : ℝ) (φ : ℝ → State) (z : ℝ × ℝ) :=
  ∑ i, projection b φ i (label b i z) • column i (background b)

def wave (b : ℝ) (φ : ℝ → State) (i : Family) (z : ℝ × ℝ) :=
  deriv (projection b φ i) (label b i z)

theorem label_apply (b : ℝ) (i : Family) (z : ℝ × ℝ) :
    label b i z = z.2 - c b i * z.1 := rfl

theorem label_ray (b : ℝ) (i j : Family) (a t : ℝ) :
    label b j (ray b i a t) = a + (c b i-c b j)*t := by
  rw [label_apply,ray]
  dsimp
  ring

theorem wave_ray (b : ℝ) (φ : ℝ → State) (i j : Family) (a t : ℝ) :
    wave b φ j (ray b i a t) = deriv (projection b φ j) (a+(c b i-c b j)*t) := by
  rw [wave,label_ray]

variable {b D : ℝ} {φ : ℝ → State}

theorem state_initial (hb : b ∈ fields) (h : PlaneProfile φ) (x : ℝ) :
    state b φ (0,x) = φ x := by
  rw [state,initial_modes hb h x]
  simp only [label_apply,mul_zero,sub_zero]

theorem state_smooth (h : PlaneProfile φ) (b : ℝ) : ContDiff ℝ ∞ (state b φ) :=
  ContDiff.sum fun i _ =>
    ((projection_smooth h b i).comp (label b i).contDiff).smul contDiff_const

theorem state_derivative (h : PlaneProfile φ) (b : ℝ) (z w : ℝ × ℝ) :
    fderiv ℝ (state b φ) z w =
      ∑ i, (wave b φ i z * label b i w) • column i (background b) := by
  have hd (i : Family) (_ : i ∈ Finset.univ) :=
    ((((projection_smooth h b i).differentiable (by simp) (label b i z)).hasDerivAt.comp_hasFDerivAt
      z (label b i).hasFDerivAt).smul_const (column i (background b)))
  have hsum := DFunLike.congr_fun (HasFDerivAt.sum hd).fderiv w
  simpa only [state,wave,Function.comp_def,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using hsum

theorem equation (hb : b ∈ fields) (h : PlaneProfile φ) (z : ℝ × ℝ) :
    fderiv ℝ (state b φ) z (1,0) +
      longitudinal (background b) (fderiv ℝ (state b φ) z (0,1)) = 0 := by
  rw [state_derivative h,state_derivative h,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,column_eigen i (background_oblique hb),smul_smul,← add_smul]
  simp [label_apply,c]

theorem projected_wave (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family) (z : ℝ × ℝ) :
    magnetosonicRow i (background b) (fderiv ℝ (state b φ) z (0,1)) = wave b φ i z := by
  rw [state_derivative h]
  have h₁ := PlaneBlock.row_synth (background_oblique hb)
    (fun j => wave b φ j z * label b j (0,1)) i
  simpa only [PlaneBlock.synth_apply,label_apply,mul_zero,sub_zero,mul_one] using h₁

theorem wave_smooth (h : PlaneProfile φ) (b : ℝ) (i : Family) : ContDiff ℝ ∞ (wave b φ i) :=
  (contDiff_infty_iff_deriv.mp (projection_smooth h b i)).2.comp (label b i).contDiff

theorem wave_transport (h : PlaneProfile φ) (b : ℝ) (i : Family) (z : ℝ × ℝ) :
    fderiv ℝ (wave b φ i) z (1,c b i) = 0 := by
  have hd := (contDiff_infty_iff_deriv.mp (projection_smooth h b i)).2.differentiable (by simp)
  have hh := (hd (label b i z)).hasDerivAt.comp_hasFDerivAt z (label b i).hasFDerivAt
  rw [show wave b φ i = deriv (projection b φ i) ∘ label b i from rfl,hh.fderiv]
  simp [ContinuousLinearMap.smul_apply,label_apply]

/-- All components of the first coefficient are uniquely determined by
the initial perturbation. No assumption on a missing component of U is
required. -/
theorem first_unique (hb : b ∈ fields) (h : PlaneProfile φ)
    {T t : ℝ} {U : ℝ × ℝ → State} (h₀ : ∀ x, U (0,x) = φ x)
    (hc : ContinuousOn U {z | z.1 ∈ Ico 0 T})
    (hd : ∀ z, z.1 ∈ Ioo 0 T → DifferentiableAt ℝ U z)
    (he : ∀ z, z.1 ∈ Ioo 0 T →
      fderiv ℝ U z (1,0) + longitudinal (background b) (fderiv ℝ U z (0,1)) = 0)
    (ht : t ∈ Ico 0 T) (x : ℝ) : U (t,x) = state b φ (t,x) := by
  have transport (L : Row) (s : ℝ)
      (hl : ∀ Z : State, L (longitudinal (background b) Z) = s * L Z) :
      L (U (t,x)) = L (φ (x-s*t)) := by
    rw [← h₀]
    refine straight (w := L ∘ U) (c := s) ht (L.continuous.comp_continuousOn hc)
      (fun z hz => L.differentiableAt.comp z (hd z hz)) ?_
    intro z hz _
    have hq := congrArg L (he z hz)
    rw [map_add,hl,map_zero] at hq
    rw [(L.hasFDerivAt.comp z (hd z hz).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,
      show ((1,s) : ℝ × ℝ) = (1,0) + s • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,map_add,map_smul,smul_eq_mul]
    exact hq
  have hn := transport (coord (mag 0)) 0 (by
    intro Z; simp [longitudinal,symbol_apply,coupling_magnetic])
  have hs := transport (coord S) 0 (by
    intro Z; simp [longitudinal,symbol_apply,coupling_entropy])
  have hp := transport (coord (v 2) + coord (mag 2)) (-b) (by
    intro Z
    simp [longitudinal,symbol_apply,coupling_velocity,coupling_magnetic,
      show (2 : Fin 3) ≠ 0 by decide]
    ring)
  have hm := transport (coord (v 2) - coord (mag 2)) b (by
    intro Z
    simp [longitudinal,symbol_apply,coupling_velocity,coupling_magnetic,
      show (2 : Fin 3) ≠ 0 by decide]
    ring)
  have hs' (a : ℝ) := (PlaneBlock.mem_tangent _).mp (tangent h a)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,coord_apply,
    (hs' _).1,(hs' _).2.1,(hs' _).2.2.1,(hs' _).2.2.2] at hn hs hp hm
  have hu : U (t,x) ∈ PlaneBlock.tangent :=
    ⟨hn,hs,by linarith only [hp,hm],by linarith only [hp,hm]⟩
  rw [PlaneBlock.decompose (background_oblique hb) (background_mag2 b) hu,state]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transport (magnetosonicRow i (background b)) (c b i) (fun Z =>
    magnetosonicRow_eigen i (background_oblique hb) Z)]
  rfl

def frame (hb : b ∈ fields) (hD : 0 ≤ D) : Frame Family where
  c := c b
  M := 7/4
  δ := 3/4
  D := D
  M_nonneg := by norm_num
  δ_pos := by norm_num
  D_nonneg := hD
  bounded := fun i => (abs_c i hb).le
  gap := fun _ _ h => (characteristic_gap h (background_mem hb)).le

theorem projection_zero (hs : ∀ x, D < |x| → φ x = 0)
    (b : ℝ) (i : Family) {x : ℝ} (hx : D < |x|) : projection b φ i x = 0 := by
  rw [projection,hs x hx,map_zero]

theorem slope_zero (hs : ∀ x, D < |x| → φ x = 0)
    (b : ℝ) (i : Family) {x : ℝ} (hx : D < |x|) : deriv (projection b φ i) x = 0 := by
  have he : projection b φ i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs hx] with y hy
    exact projection_zero hs b i hy
  rw [he.deriv_eq,deriv_const]

theorem wave_support (hs : ∀ x, D < |x| → φ x = 0) {i : Family} {z : ℝ × ℝ}
    (hn : wave b φ i z ≠ 0) : |z.2-c b i*z.1| ≤ D :=
  le_of_not_gt fun h => hn (slope_zero hs b i h)

theorem pair_zero (hb : b ∈ fields) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) {j k : Family} (hjk : j ≠ k)
    {z : ℝ × ℝ} (ht : 8*D/3 < z.1) : wave b φ j z * wave b φ k z = 0 := by
  by_contra hn
  have hw := mul_ne_zero_iff.mp hn
  have hh := (frame hb hD).time_le hjk (x := z.2) (t := z.1)
    (by linarith only [ht,hD]) (wave_support hs hw.1) (wave_support hs hw.2)
  change z.1 ≤ 2*D/(3/4) at hh
  linarith only [ht,hh]

theorem far_label (hb : b ∈ fields) (hD : 0 ≤ D) {i j : Family} (hij : i ≠ j)
    {a t : ℝ} (ht : 4*(|a|+D)/3 < t) : D < |label b j (ray b i a t)| := by
  have hp : 0 ≤ t := by linarith only [ht,hD,abs_nonneg a]
  have hg := mul_le_mul_of_nonneg_right (frame hb hD |>.gap hij) hp
  change 3/4*t ≤ |c b i-c b j| * t at hg
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp] at hg
  have he : (c b i-c b j)*t = label b j (ray b i a t)-a := by rw [label_ray];ring
  rw [he] at hg
  linarith only [ht,hg,abs_sub (label b j (ray b i a t)) a]

theorem separated_state (hb : b ∈ fields) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) {a t : ℝ}
    (ht : 4*(|a|+D)/3 < t) :
    state b φ (ray b i a t) = projection b φ i a • column i (background b) := by
  rw [state, Finset.sum_eq_single i]
  · simp [label_ray]
  · intro j _ hj
    rw [projection_zero hs b j (far_label hb hD hj.symm ht),zero_smul]
  · simp

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.equation
#print axioms MHDFourCusp.MHD.General.first_unique
#print axioms MHDFourCusp.MHD.General.pair_zero
#print axioms MHDFourCusp.MHD.General.separated_state
