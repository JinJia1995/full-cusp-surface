import MHDFourCusp.PlaneBlock
import MHDFourCusp.InitialTest
import MHDFourCusp.Order
import MHDFourCusp.CoefficientSupport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The first variation at the oblique MHD rest state

Section 3, equation `ip:linear`. We solve the frozen Cauchy problem in the
eight physical variables. The vanishing of the other four components of
the perturbation follows by scalar transport, even in the uniqueness
argument. The four surviving components overlap only for a bounded time.
-/

noncomputable section
namespace MHDFourCusp.MHD.Linearized

open PlaneBlock CoefficientSupport Set Filter
open scoped Topology ContDiff

/-- The initial label of the straight characteristic through a point. -/
def label (i : Family) : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - i.c • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem label_apply (i : Family) (z : ℝ × ℝ) : label i z = z.2 - i.c * z.1 := rfl

theorem projected_smooth (i : Family) : ContDiff ℝ ∞ (projected i) :=
  (magnetosonicRow i rest).contDiff.comp profile_smooth

theorem projected_zero {x : ℝ} (i : Family) (h : 1 ≤ |x|) : projected i x = 0 := by
  rw [projected, profile_outside h, map_zero]

theorem slope_zero {x : ℝ} (i : Family) (h : 1 ≤ |x|) : deriv (projected i) x = 0 := by
  rw [projected_deriv, Bump.slope_eq, Bump.outside h, mul_zero, mul_zero]

/-- The four amplitudes are projections of a single physical perturbation. -/
def state (z : ℝ × ℝ) : State :=
  ∑ i : Family, projected i (label i z) • column i rest

theorem state_tangent (z : ℝ × ℝ) : state z ∈ tangent :=
  synth_mem rest_mag2 (fun i => projected i (label i z))

theorem state_smooth : ContDiff ℝ ∞ state :=
  ContDiff.sum (fun i _ =>
    ((projected_smooth i).comp (label i).contDiff).smul contDiff_const)

theorem state_initial (x : ℝ) : state (0, x) = profile x := by
  rw [state, profile_decompose]
  simp only [label_apply, mul_zero, sub_zero, projected_eq]

theorem state_row (i : Family) (z : ℝ × ℝ) :
    magnetosonicRow i rest (state z) = projected i (label i z) :=
  row_synth rest_oblique (fun j => projected j (label j z)) i

theorem state_derivative (z h : ℝ × ℝ) :
    fderiv ℝ state z h =
      ∑ i : Family, (deriv (projected i) (label i z) * label i h) • column i rest := by
  have hd (i : Family) (_ : i ∈ Finset.univ) :=
    ((((projected_smooth i).differentiable (by simp) (label i z)).hasDerivAt.comp_hasFDerivAt
      z (label i).hasFDerivAt).smul_const (column i rest))
  have hsum := DFunLike.congr_fun (HasFDerivAt.sum hd).fderiv h
  simpa only [state, Function.comp_def, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] using hsum

theorem equation (z : ℝ × ℝ) :
    fderiv ℝ state z (1, 0) + longitudinal rest (fderiv ℝ state z (0, 1)) = 0 := by
  rw [state_derivative, state_derivative, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, column_eigen i rest_oblique, eigenvalue_rest, smul_smul, ← add_smul]
  simp [label_apply]

/-- Spatial derivative projected onto the eigenrow at rest. -/
def wave (i : Family) (z : ℝ × ℝ) : ℝ :=
  magnetosonicRow i rest (fderiv ℝ state z (0, 1))

theorem wave_eq (i : Family) (z : ℝ × ℝ) : wave i z = deriv (projected i) (label i z) := by
  rw [wave, state_derivative]
  have hr := row_synth rest_oblique
    (fun j => deriv (projected j) (label j z) * label j (0, 1)) i
  simpa only [synth_apply, label_apply, mul_zero, sub_zero, mul_one] using hr

theorem wave_smooth (i : Family) : ContDiff ℝ ∞ (wave i) := by
  rw [funext (wave_eq i)]
  exact (contDiff_infty_iff_deriv.mp (projected_smooth i)).2.comp (label i).contDiff

theorem wave_transport (i : Family) (z : ℝ × ℝ) :
    fderiv ℝ (wave i) z (1, i.c) = 0 := by
  have hd := (contDiff_infty_iff_deriv.mp (projected_smooth i)).2.differentiable (by simp)
  have hh := (hd (label i z)).hasDerivAt.comp_hasFDerivAt z (label i).hasFDerivAt
  rw [show wave i = deriv (projected i) ∘ label i from funext (wave_eq i), hh.fderiv]
  simp [ContinuousLinearMap.smul_apply, label_apply]

theorem wave_initial (i : Family) (x : ℝ) : wave i (0, x) = deriv (projected i) x := by
  simp [wave_eq, label_apply]

/-- The comparison solution need only be continuous up to the initial slice
and differentiable in the interior. No vanishing components are assumed. -/
structure Solution (U : ℝ × ℝ → State) (T : ℝ) : Prop where
  initial : ∀ x, U (0, x) = profile x
  continuous : ContinuousOn U {z | z.1 ∈ Ico 0 T}
  regular : ∀ z, z.1 ∈ Ioo 0 T → DifferentiableAt ℝ U z
  equation : ∀ z, z.1 ∈ Ioo 0 T →
    fderiv ℝ U z (1, 0) + longitudinal rest (fderiv ℝ U z (0, 1)) = 0

theorem solution (T : ℝ) : Solution state T :=
  ⟨state_initial, state_smooth.continuous.continuousOn,
   fun z _ => state_smooth.differentiable (by simp) z, fun z _ => equation z⟩

variable {U : ℝ × ℝ → State} {T t x : ℝ}

theorem Solution.row (h : Solution U T) (ht : t ∈ Ico 0 T) (x : ℝ)
    (L : Row) (c : ℝ) (hl : ∀ Z : State, L (longitudinal rest Z) = c * L Z) :
    L (U (t, x)) = L (profile (x - c * t)) := by
  rw [← h.initial]
  refine straight (w := L ∘ U) (c := c) ht (L.continuous.comp_continuousOn h.continuous)
    (fun z hz => L.differentiableAt.comp z (h.regular z hz)) ?_
  intro z hz _
  have he := congrArg L (h.equation z hz)
  rw [map_add, hl, map_zero] at he
  rw [(L.hasFDerivAt.comp z (h.regular z hz).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,
    show ((1, c) : ℝ × ℝ) = (1, 0) + c • ((0, 1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_add, map_smul, smul_eq_mul]
  exact he

theorem Solution.tangent (h : Solution U T) (ht : t ∈ Ico 0 T) (x : ℝ) :
    U (t, x) ∈ PlaneBlock.tangent := by
  have hn := h.row ht x (coord (mag 0)) 0 (by
    intro Z; simp [longitudinal, symbol_apply, coupling_magnetic])
  have hs := h.row ht x (coord S) 0 (by
    intro Z; simp [longitudinal, symbol_apply, coupling_entropy])
  have hp := h.row ht x (coord (v 2) + coord (mag 2)) (-1) (by
    intro Z; simp [longitudinal, symbol_apply, coupling_velocity,
      coupling_magnetic, show (2 : Fin 3) ≠ 0 by decide])
  have hm := h.row ht x (coord (v 2) - coord (mag 2)) 1 (by
    intro Z; simp [longitudinal, symbol_apply, coupling_velocity,
      coupling_magnetic, show (2 : Fin 3) ≠ 0 by decide]; ring)
  have ht' (a : ℝ) := (mem_tangent _).mp (profile_mem a)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, coord_apply,
    (ht' _).1, (ht' _).2.1, (ht' _).2.2.1, (ht' _).2.2.2] at hn hs hp hm
  exact ⟨hn, hs, by linarith only [hp, hm], by linarith only [hp, hm]⟩

theorem Solution.unique (h : Solution U T) (ht : t ∈ Ico 0 T) (x : ℝ) :
    U (t, x) = state (t, x) := by
  rw [decompose rest_oblique rest_mag2 (h.tangent ht x), state]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.row ht x (magnetosonicRow i rest) i.c (by
    intro Z; rw [magnetosonicRow_eigen i rest_oblique, eigenvalue_rest])]
  rfl

/-- The smallest rest-state speed gap among the four surviving families is one. -/
theorem speed_gap {i j : Family} (h : i ≠ j) : 1 ≤ |i.c - j.c| := by
  rw [le_abs]
  cases i <;> cases j <;>
    simp [Family.c, Family.speed, Family.sign, Family.branch] at h ⊢ <;>
    first | left; linarith [Family.d_lower] | right; linarith [Family.d_lower]

def frame : Frame Family where
  c := Family.c
  M := 2
  δ := 1
  D := 1
  M_nonneg := by norm_num
  δ_pos := by norm_num
  D_nonneg := by norm_num
  bounded i := by
    rw [Family.abs_c, Family.speed]
    rcases i.branch_cases with h | h <;> linarith [Family.d_upper]
  gap := fun _ _ h => speed_gap h

/-- The actual linearized wave is the degree-one input of `ip:support`,
independently of any higher coefficients. -/
theorem first_hierarchy {H : Coefficients Family} (hw : H.w 1 = wave) (T : ℝ) :
    Hierarchy frame H 1 T where
  initial m hm h₁ i x hx := by
    have : m = 1 := by omega
    rw [this, hw, wave_initial]
    exact slope_zero i hx.le
  continuous m hm h₁ i := by
    have : m = 1 := by omega
    rw [this, hw]
    exact (wave_smooth i).continuous.continuousOn
  regular m hm h₁ i z _ := by
    have : m = 1 := by omega
    rw [this, hw]
    exact (wave_smooth i).differentiable (by simp) z
  transport m hm h₁ i z _ := by
    have : m = 1 := by omega
    have hf : H.flux 1 i = fun _ => 0 := by ext; simp [Coefficients.flux]
    rw [this, hw, show frame.c i = i.c from rfl, wave_transport, hf, fderiv_const]
    simp [Coefficients.source]

/-- Characteristic through the initial point `a`. -/
def ray (i : Family) (a s : ℝ) : ℝ × ℝ := (s, a + i.c * s)

theorem label_ray (i j : Family) (a s : ℝ) :
    label j (ray i a s) = a + (i.c - j.c) * s := by
  rw [label_apply, ray]
  dsimp
  ring

theorem wave_ray (i j : Family) (a s : ℝ) :
    wave j (ray i a s) = deriv (projected j) (a + (i.c - j.c) * s) := by
  rw [wave_eq, label_ray]

theorem pair_zero {j k : Family} (h : j ≠ k) {z : ℝ × ℝ} (hz : 2 ≤ z.1) :
    wave j z * wave k z = 0 := by
  rw [wave_eq, wave_eq]
  by_cases hj : 1 ≤ |label j z|
  · rw [slope_zero j hj, zero_mul]
  by_cases hk : 1 ≤ |label k z|
  · rw [slope_zero k hk, mul_zero]
  have hp : 0 ≤ z.1 := by linarith
  have hg := mul_le_mul_of_nonneg_right (speed_gap h) hp
  have he : (j.c - k.c) * z.1 = label k z - label j z := by
    rw [label_apply, label_apply]; ring
  rw [← abs_of_nonneg hp] at hg
  rw [← abs_mul, he, abs_of_nonneg hp] at hg
  linarith [abs_sub (label k z) (label j z)]

theorem far_label {i j : Family} (h : i ≠ j) {a s : ℝ} (hs : |a| + 1 ≤ s) :
    1 ≤ |label j (ray i a s)| := by
  have hp : 0 ≤ s := by linarith [abs_nonneg a]
  have hg := mul_le_mul_of_nonneg_right (speed_gap h) hp
  have he : (i.c - j.c) * s = label j (ray i a s) - a := by rw [label_ray]; ring
  rw [← abs_of_nonneg hp] at hg
  rw [← abs_mul, he, abs_of_nonneg hp] at hg
  linarith [abs_sub (label j (ray i a s)) a]

theorem other_wave_zero {i j : Family} (h : i ≠ j) {a s : ℝ} (hs : |a| + 1 ≤ s) :
    wave j (ray i a s) = 0 := by
  rw [wave_eq]; exact slope_zero j (far_label h hs)

theorem separated_state (i : Family) {a s : ℝ} (hs : |a| + 1 ≤ s) :
    state (ray i a s) = projected i a • column i rest := by
  rw [state, Finset.sum_eq_single i]
  · simp [label_ray]
  · intro j _ hji
    rw [projected_zero j (far_label hji.symm hs), zero_smul]
  · simp

section Variation

/-- A differentiable family in the amplitude on a fixed regular slab.
The PDE uses the two space-time directions of the full differential.
Here `A (ε,z)` is a state at amplitude `ε` and event `z=(t,x)`. -/
structure SmoothFamily (A : ℝ × (ℝ × ℝ) → State) (T : ℝ) : Prop where
  regular : ∀ z, z.1 ∈ Ico 0 T → ContDiffAt ℝ 2 A (0, z)
  base : ∀ z, z.1 ∈ Ico 0 T → A (0, z) = rest
  initial : ∀ x, ∀ᶠ ε in 𝓝 (0 : ℝ), A (ε, (0, x)) = data ε x
  pde : ∀ z, z.1 ∈ Ioo 0 T → ∀ᶠ ε in 𝓝 (0 : ℝ),
    fderiv ℝ A (ε, z) (0, (1, 0)) +
      longitudinal (A (ε, z)) (fderiv ℝ A (ε, z) (0, (0, 1))) = 0

def variation (A : ℝ × (ℝ × ℝ) → State) (z : ℝ × ℝ) : State :=
  fderiv ℝ A (0, z) (1, 0)

variable {A : ℝ × (ℝ × ℝ) → State} {z : ℝ × ℝ}

theorem variation_derivative (h : ContDiffAt ℝ 2 A (0, z)) :
    HasDerivAt (fun ε => A (ε, z)) (variation A z) 0 :=
  (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z))

private theorem variation_fderiv (h : ContDiffAt ℝ 2 A (0, z)) :
    HasFDerivAt (variation A)
      ((fderiv ℝ (fderiv ℝ A) (0, z)).flip (1, 0) |>.comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z := by
  have h₂ := ((h.fderiv_right (m := 1) (by decide)).differentiableAt
    le_rfl).hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0) : ℝ × (ℝ × ℝ)) (0,z))
  rw [ContinuousLinearMap.comp_zero, zero_add] at h₂
  exact h₂.comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id _))

/-- The mixed derivative is obtained by symmetry of the second differential. -/
theorem mixed (h : ContDiffAt ℝ 2 A (0, z)) (v : ℝ × ℝ) :
    HasDerivAt (fun ε => fderiv ℝ A (ε, z) (0, v))
      (fderiv ℝ (variation A) z v) 0 := by
  have h₂ := ((h.fderiv_right (m := 1) (by decide)).differentiableAt
    le_rfl).hasFDerivAt.clm_apply (hasFDerivAt_const ((0,v) : ℝ × (ℝ × ℝ)) (0,z))
  rw [ContinuousLinearMap.comp_zero, zero_add] at h₂
  have hh := h₂.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z))
  rw [(variation_fderiv h).fderiv]
  change HasDerivAt _ (fderiv ℝ (fderiv ℝ A) (0, z) (0,v) (1,0)) _
  rw [h.isSymmSndFDerivAt (by simp) (0, v) (1, 0)]
  exact hh

theorem SmoothFamily.base_zero (h : SmoothFamily A T) (hz : z.1 ∈ Ioo 0 T) (v : ℝ × ℝ) :
    fderiv ℝ A (0, z) (0, v) = 0 := by
  have hb : (fun q => A (0, q)) =ᶠ[𝓝 z] fun _ => rest := by
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds hz.1 hz.2)] with q hq
    exact h.base q ⟨hq.1.le, hq.2⟩
  have hd := ((h.regular z ⟨hz.1.le, hz.2⟩).differentiableAt
    (by decide)).hasFDerivAt.comp z
      ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id _))
  have he := hb.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const] at he
  exact DFunLike.congr_fun (hd.fderiv.symm.trans he) v

theorem SmoothFamily.linearizes (h : SmoothFamily A T) (hT : 0 < T) :
    Solution (variation A) T where
  initial x := by
    have hv := variation_derivative (h.regular (0,x) ⟨le_rfl, hT⟩)
    have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (profile x)).const_add rest)
    rw [one_smul] at hd
    exact hv.unique (hd.congr_of_eventuallyEq (h.initial x))
  continuous z hz :=
    (variation_fderiv (h.regular z hz)).continuousAt.continuousWithinAt
  regular z hz :=
    (variation_fderiv (h.regular z ⟨hz.1.le, hz.2⟩)).differentiableAt
  equation z hz := by
    have hc := h.regular z ⟨hz.1.le, hz.2⟩
    have ho : A (0, z) ∈ Ω := by rw [h.base z ⟨hz.1.le,hz.2⟩]; exact rest_oblique.1
    have hs := ((symbol_smooth 0 ho).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 (variation_derivative hc)
    have hh := (mixed hc (1, 0)).add (hs.clm_apply (mixed hc (0, 1)))
    have he := hh.unique ((hasDerivAt_const (0:ℝ) (0:State)).congr_of_eventuallyEq (h.pde z hz))
    simp only [Function.comp_apply, h.base_zero hz, map_zero, zero_add,
      h.base z ⟨hz.1.le,hz.2⟩] at he
    exact he

theorem SmoothFamily.state_deriv (h : SmoothFamily A T) (hz : z.1 ∈ Ico 0 T) :
    HasDerivAt (fun ε => A (ε, z)) (state z) 0 := by
  have he := (h.linearizes (hz.1.trans_lt hz.2)).unique hz z.2
  have hd := variation_derivative (h.regular z hz)
  rwa [← show variation A z = state z from he]

theorem SmoothFamily.wave_deriv (h : SmoothFamily A T) (hz : z.1 ∈ Ioo 0 T) (i : Family) :
    HasDerivAt (fun ε => magnetosonicRow i (A (ε, z)) (fderiv ℝ A (ε, z) (0, (0, 1))))
      (wave i z) 0 := by
  have hc := h.regular z ⟨hz.1.le, hz.2⟩
  have ho : A (0, z) ∈ oblique := by rw [h.base z ⟨hz.1.le,hz.2⟩]; exact rest_oblique
  have hs := ((magnetosonicRow_smooth i ho).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 (variation_derivative hc)
  have he : variation A =ᶠ[𝓝 z] state := by
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds hz.1 hz.2)] with q hq
    exact (h.linearizes (hz.1.trans hz.2)).unique ⟨hq.1.le, hq.2⟩ q.2
  have hh := hs.clm_apply (mixed hc (0, 1))
  simp only [Function.comp_apply, h.base_zero hz, map_zero, zero_add,
    h.base z ⟨hz.1.le,hz.2⟩, he.fderiv_eq (𝕜 := ℝ)] at hh
  exact hh

end Variation

end MHDFourCusp.MHD.Linearized
end
