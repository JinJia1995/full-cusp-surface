import MHDFourCusp.GeneralInitialJets

/-!
# Exact expansion of the unscaled initial magnetosonic modes

Apply Taylor's formula in the perturbation size only to the smooth
physical row, before solving the Cauchy problem. The remainder has a
fixed interval of integration and every label derivative is continuous
on compact families. No differentiability of a solution operator in
the amplitude parameter is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff Interval

def clip (s : ℝ) := max 0 (min 1 s)

theorem clip_mem (s : ℝ) : clip s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

def modeTail (b : ℝ) (φ : ℝ → State) (ε : ℝ) (i : Family) (x : ℝ) :=
  ∫ s in (0:ℝ)..1, (1-s) * modeBend b φ (clip s * ε) i x

theorem modeTail_jets {A : Type*} [TopologicalSpace A] {b ε : A → ℝ}
    {φ : A → ℝ → State} (hb : Continuous b) (he : Continuous ε) (hf : LabelJets φ)
    (hu : ∀ p s, s ∈ Icc (0:ℝ) 1 → ∀ x, data (b p) (φ p) (s*ε p) x ∈ oblique)
    (i : Family) : LabelJets fun p => modeTail (b p) (φ p) (ε p) i := by
  have h₀ : Continuous (fun z : A × ℝ => clip z.2 * ε z.1) :=
    (clip_continuous.comp continuous_snd).mul (he.comp continuous_fst)
  have h₁ := (mode_jets (hb.comp continuous_fst) h₀ (hf.param continuous_fst)
    (fun z x => hu _ _ (clip_mem _) _) i).2.2
  have h₂ : Continuous (fun z : A × ℝ => 1-z.2) := continuous_const.sub continuous_snd
  exact ((LabelJets.const h₂).mul h₁).integral zero_le_one

variable {b ε : ℝ} {φ : ℝ → State} {x : ℝ}

private theorem row_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {G : State → E} (h : ContDiffAt ℝ ∞ G (data b φ (s*ε) x)) :
    HasDerivAt (fun t => G (data b φ (t*ε) x))
      (ε • fderiv ℝ G (data b φ (s*ε) x) (φ x)) s := by
  have hd : HasDerivAt (fun t => data b φ (t*ε) x) (ε • φ x) s := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' s).mul_const ε).smul_const (φ x)).const_add (background b))
  have hm := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd
  rw [map_smul] at hm
  exact hm

private theorem eval_fixed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E →L[ℝ] F} {R : E →L[ℝ] F} {s : ℝ}
    (h : HasDerivAt L (ε • R) s) (v : E) :
    HasDerivAt (fun t => L t v) (ε • R v) s := by
  have hm := h.clm_apply (hasDerivAt_const s v)
  rw [map_zero,add_zero,ContinuousLinearMap.smul_apply] at hm
  exact hm

private theorem mode_derivative {s : ℝ} (hu : data b φ (s*ε) x ∈ oblique)
    (i : Family) :
    HasDerivAt (fun t => mode b φ (t*ε) i x) (ε * modeSlope b φ (s*ε) i x) s ∧
    HasDerivAt (fun t => modeSlope b φ (t*ε) i x) (ε * modeBend b φ (s*ε) i x) s := by
  have h₀ := magnetosonicRow_smooth i hu
  have h₁ := h₀.fderiv_right (m := ∞) (by simp)
  exact ⟨eval_fixed (row_line h₀) (deriv φ x),
    eval_fixed (eval_fixed (row_line h₁) (φ x)) (deriv φ x)⟩

theorem mode_expansion (h : PlaneProfile φ)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, data b φ (s*ε) x ∈ oblique) (i : Family) :
    mode b φ ε i x = deriv (projection b φ i) x + ε * initialShift b φ i x +
      ε^2 * modeTail b φ ε i x := by
  let g s := mode b φ (s*ε) i x + (1-s) * (ε * modeSlope b φ (s*ε) i x)
  let u s := (1-s) * modeBend b φ (clip s*ε) i x
  have hg (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt g (ε^2 * u s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    obtain ⟨h₁,h₂⟩ := mode_derivative (hu s hs) i
    have hh := h₁.add (((hasDerivAt_id' s).const_sub 1).mul (h₂.const_mul ε))
    have he : clip s = s := by rw [clip,min_eq_right hs.2,max_eq_right hs.1]
    convert hh using 1
    unfold u
    rw [he]
    ring
  have hu' (s : ℝ) : data b φ (clip s*ε) x ∈ oblique := hu _ (clip_mem s)
  have hc : Continuous (fun s => data b φ (clip s*ε) x) :=
    continuous_const.add ((clip_continuous.mul continuous_const).smul continuous_const)
  have hc' : Continuous (fun s => rowSecond i (data b φ (clip s*ε) x)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hr := (magnetosonicRow_smooth i (hu' s)).fderiv_right (m := ∞) (by simp)
    exact (hr.fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := fun s => data b φ (clip s*ε) x) hc.continuousAt
  have hv : Continuous u := (continuous_const.sub continuous_id).mul
    (((hc'.clm_apply continuous_const).clm_apply continuous_const).clm_apply continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
    ((hv.intervalIntegrable _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul] at he
  have h₀ : mode b φ 0 i x = deriv (projection b φ i) x := by
    simp [mode,data,projection_deriv h]
  have h₁ : modeSlope b φ 0 i x = initialShift b φ i x := by
    simp [modeSlope,data,initialShift,rowFirst]
  simp only [g,one_mul,zero_mul,sub_self,zero_add,add_zero,sub_zero,h₀,h₁] at he
  exact (eq_add_of_sub_eq' he.symm)

end MHDFourCusp.MHD.General
end
