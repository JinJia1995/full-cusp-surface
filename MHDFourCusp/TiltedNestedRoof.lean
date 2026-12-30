import MHDFourCusp.TiltedRoofSlope
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Cut off the relative height on a fixed normal collar, then lift
the roof with a wider taper. The two radii and the two small times
are chosen before the individual cut and the entrance height. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter
open scoped Topology
namespace MHDFourCusp.TiltedCutoff

private theorem bump_deriv_bound {c : ℝ} (φ : ContDiffBump c) :
    ∃ M ≥ (0:ℝ), ∀ x, |deriv (⇑φ) x| ≤ M := by
  obtain ⟨M,hM⟩ := (φ.contDiff.continuous_deriv (n := ∞) (by simp)).bounded_above_of_compact_support
    φ.hasCompactSupport.deriv
  exact ⟨max 0 M,le_max_left _ _,fun x =>
    (by simpa only [Real.norm_eq_abs] using hM x : |deriv (⇑φ) x| ≤ M).trans
       (le_max_right _ _)⟩

private theorem normal_bump_slope (ψ : ℝ → ℝ) (x : Space)
    (hd : DifferentiableAt ℝ ψ (axis x)) :
    slopeSize (ψ ∘ axis) x = |deriv ψ (axis x)| := by
  have h (j : Fin 3) : g (ψ ∘ axis) x j =
      if j = 0 then deriv ψ (axis x) else 0 := by
    unfold g
    rw [(hd.hasDerivAt.hasFDerivAt.comp x axis.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    by_cases hj : j = 0
    · subst j; simp [axis,e,Pi.single_apply]
    · simp [axis,e,Pi.single_apply,hj,Ne.symm hj]
  rw [slopeSize,Finset.sum_eq_single 0]
  · rw [h,if_pos rfl]
  · intro j _ hj; rw [h,if_neg hj,abs_zero]
  · simp

theorem nested_roof_geometry (center c₀ cap r a₁ a₂ a₃ a₄ : ℝ)
    (hc₀ : 0 ≤ c₀) (hc : c₀ < cap) (hr : 0 < r)
    (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    ∃ η > 0, ∃ d > 0, d < r ∧
      ∀ (a : ℝ) (h : Space → ℝ), 0 < a → ContDiff ℝ ∞ h →
        (∀ x, 0 ≤ h x ∧ h x ≤ η) →
        (∀ x, |axis x-center| ≤ a₂ → slopeSize h x ≤ c₀) →
      ∃ R T : Space → ℝ,
        ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
        (∀ x, a ≤ R x ∧ R x ≤ a+h x ∧ slopeSize R x ≤ cap ∧ slopeSize T x ≤ cap) ∧
        (∀ x, 0 ≤ T x-R x ∧ T x-R x ≤ d) ∧
        (∀ x, |axis x-center| ≤ a₁ → R x = a+h x) ∧
        (∀ x, a₂ < |axis x-center| → R =ᶠ[𝓝 x] fun _ => a) ∧
        (∀ x, |axis x-center| ≤ a₃ → T x-R x = d) ∧
        (∀ x, a₄ ≤ |axis x-center| → T x = R x) ∧
        (∀ v : Space, axis v = 0 → Function.Periodic h v →
          Function.Periodic R v ∧ Function.Periodic T v) := by
  let χ : ContDiffBump center := ⟨a₁,a₂,h₁,h₁₂⟩
  let ψ : ContDiffBump center := ⟨a₃,a₄,h₁.trans (h₁₂.trans h₂₃),h₃₄⟩
  obtain ⟨M,hM,hχM⟩ := bump_deriv_bound χ
  obtain ⟨B,hB,hψB⟩ := bump_deriv_bound ψ
  let η := (cap-c₀)/(M+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hc) (by positivity)
  have hηM : η*M ≤ cap-c₀ := by
    have hh : η*(M+1)=cap-c₀ := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hη]
  obtain ⟨d,hd,hdr,hroof⟩ := uniform_roof_lift cap B r (hc₀.trans_lt hc) hB hr
  refine ⟨η,hη,d,hd,hdr,?_⟩
  intro a h _ha hs hh hslope
  let R := localized a χ h
  let T := lift R (ψ ∘ axis) d
  have hχs : ContDiff ℝ ∞ (⇑χ : ℝ → ℝ) := χ.contDiff
  have hψs : ContDiff ℝ ∞ (⇑ψ : ℝ → ℝ) := ψ.contDiff
  have hRs : ContDiff ℝ ∞ R := contDiff_const.add ((χ.contDiff.comp axis.contDiff).mul hs)
  have hφs : ContDiff ℝ ∞ (ψ ∘ axis) := ψ.contDiff.comp axis.contDiff
  have hTs : ContDiff ℝ ∞ T := hRs.add (contDiff_const.mul hφs)
  have hcut (x : ℝ) (hx : a₂ < |x-center|) : χ x = 0 := χ.zero_of_le_dist (by
    simpa only [Real.dist_eq] using hx.le)
  have hplateau (x : ℝ) (hx : |x-center| ≤ a₃) : ψ x = 1 := ψ.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall,Real.dist_eq] using hx)
  have hCont : Continuous (fun x : Space => |axis x-center|) :=
    (axis.continuous.sub continuous_const).abs
  have hflat (x : Space) (hx : a₂ < |axis x-center|) : R =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [(isOpen_lt continuous_const hCont).mem_nhds hx] with y hy
    simp [R,localized,hcut _ hy]
  have hzero (x : Space) (hx : a₂ < |axis x-center|) (j : Fin 3) :
      g R x j = 0 := by
    rw [g,(hflat x hx).fderiv_eq,fderiv_const]
    rfl
  have hRc (x : Space) : slopeSize R x ≤ cap := by
    by_cases hx : |axis x-center| ≤ a₂
    · have hspec := slope a χ h x (hχs.differentiable (by simp) _) (hs.differentiable (by simp) _)
        (χ.nonneg' _) χ.le_one
      have hb : |h x| * |deriv (⇑χ) (axis x)| ≤ η*M := by
        rw [abs_of_nonneg (hh x).1]
        exact mul_le_mul (hh x).2 (hχM _) (abs_nonneg _) hη.le
      change slopeSize R x ≤ slopeSize h x + |h x| * |deriv (⇑χ) (axis x)| at hspec
      exact hspec.trans (by linarith only [hslope x hx,hb,hηM])
    · simpa only [slopeSize,hzero x (lt_of_not_ge hx),abs_zero,Finset.sum_const_zero]
        using hc₀.trans hc.le
  have hdis (x : Space) :
      (∀ j, g R x j = 0) ∨ (∀ j, g (ψ ∘ axis) x j = 0) := by
    by_cases hx : |axis x-center| ≤ a₂
    · right
      intro j
      have he : (ψ ∘ axis) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt hCont continuous_const).mem_nhds (hx.trans_lt h₂₃)] with y hy
        exact hplateau _ hy.le
      rw [g,he.fderiv_eq,fderiv_const]
      rfl
    · exact Or.inl (hzero x (lt_of_not_ge hx))
  have HT := hroof R (ψ ∘ axis) (fun x =>
    ⟨hRs.differentiable (by simp) x,hφs.differentiable (by simp) x⟩)
    (fun _ => ⟨ψ.nonneg' _,ψ.le_one⟩) hRc
    (fun x => (normal_bump_slope ψ x (hψs.differentiable (by simp) _)).trans_le (hψB _))
    hdis
  refine ⟨R,T,hRs,hTs,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    refine ⟨?_,?_,hRc x,(HT x).2.2⟩
    · exact le_add_of_nonneg_right (mul_nonneg (χ.nonneg' _) (hh x).1)
    · exact add_le_add_left (mul_le_of_le_one_left (hh x).1 χ.le_one) a
  · intro x
    change 0 ≤ (R x+d*ψ (axis x))-R x ∧ (R x+d*ψ (axis x))-R x ≤ d
    rw [add_sub_cancel_left]
    exact ⟨mul_nonneg hd.le (ψ.nonneg' _),mul_le_of_le_one_right hd.le ψ.le_one⟩
  · intro x hx
    have he : χ (axis x) = 1 := χ.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall,Real.dist_eq] using hx)
    simp [R,localized,he]
  · exact hflat
  · intro x hx
    simp [T,lift,hplateau _ hx]
  · intro x hx
    have e : ψ (axis x) = 0 := ψ.zero_of_le_dist (by
      simpa only [Real.dist_eq] using hx)
    simp [T,lift,e]
  · intro v hv hp
    have hR : Function.Periodic R v := periodic a χ h hv hp
    refine ⟨hR,fun x => ?_⟩
    simp [T,lift,hR x,map_add,hv]

end MHDFourCusp.TiltedCutoff
#print axioms MHDFourCusp.TiltedCutoff.nested_roof_geometry
