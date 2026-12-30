import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single positive restart time preserves all roots in a strictly
padded pressure bracket. The radius depends on uniform time and mixed
derivative bounds, not on the continuity radius at an individual cut. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.TiltedPressureBracket
open Set

/-- The inequalities are suitable for a whole family of cuts: the time
step is chosen before the pressure profile and before the target label. -/
theorem uniform_time (T δ γ M₀ M₁ : ℝ)
    (hT : 0 < T) (hδ : 0 < δ) (hγ : 0 < γ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    ∃ d > 0, d ≤ T ∧
      ∀ (P : ℝ → ℝ → ℝ) (l r A B : ℝ), l < r →
      P 0 l ≤ A-δ → B+δ ≤ P 0 r →
      (∀ x ∈ Icc l r, γ ≤ deriv (P 0) x) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc l r, DifferentiableAt ℝ (P t) x) →
      (∀ x ∈ Icc l r, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ (fun s => P s x) t ∧
          |deriv (fun s => P s x) t| ≤ M₀) →
      (∀ x ∈ Icc l r, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ (fun s => deriv (P s) x) t ∧
          |deriv (fun s => deriv (P s) x) t| ≤ M₁) →
      ∀ t ∈ Icc 0 d, (P t l ≤ A-δ/2 ∧ B+δ/2 ≤ P t r ∧
        (∀ x ∈ Icc l r, γ/2 ≤ deriv (P t) x)) ∧
        ∀ c ∈ Icc A B, ∃! x, x ∈ Ioo l r ∧ P t x = c := by
  let d := min (T/2) (min (δ/(2*(M₀+1))) (γ/(2*(M₁+1))))
  have dT : d ≤ T := (min_le_left _ _).trans (by linarith)
  refine ⟨d,lt_min (by positivity) (lt_min (by positivity) (by positivity)),dT,?_⟩
  intro P l r A B hlr hl hr hder hspace htime hmix t ht
  have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans dT⟩
  have tz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h₁ : M₀*t ≤ δ/2 := by
    have hd : d ≤ δ/(2*(M₀+1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (show 0 < 2*(M₀+1) by positivity)).mp (ht.2.trans hd)
    nlinarith only [h,ht.1]
  have h₂ : M₁*t ≤ γ/2 := by
    have hd : d ≤ γ/(2*(M₁+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 2*(M₁+1) by positivity)).mp (ht.2.trans hd)
    nlinarith only [h,ht.1]
  have drift (x : ℝ) (hx : x ∈ Icc l r) : |P t x-P 0 x| ≤ M₀*t := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (htime x hx s hs).1)
        (fun s hs => by rw [Real.norm_eq_abs]; exact (htime x hx s hs).2) tz htT
  have drift' (x : ℝ) (hx : x ∈ Icc l r) :
      |deriv (P t) x-deriv (P 0) x| ≤ M₁*t := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hmix x hx s hs).1)
        (fun s hs => by rw [Real.norm_eq_abs]; exact (hmix x hx s hs).2) tz htT
  have left_margin : P t l ≤ A-δ/2 := by
    have h := (abs_le.mp (drift l (left_mem_Icc.mpr hlr.le))).2
    linarith only [h,h₁,hl]
  have right_margin : B+δ/2 ≤ P t r := by
    have h := (abs_le.mp (drift r (right_mem_Icc.mpr hlr.le))).1
    linarith only [h,h₁,hr]
  have slope (x : ℝ) (hx : x ∈ Icc l r) : γ/2 ≤ deriv (P t) x := by
    have hh := (abs_le.mp (drift' x hx)).1
    linarith only [hder x hx,hh,h₂]
  refine ⟨⟨left_margin,right_margin,slope⟩,?_⟩
  intro c hc
  have lower : P t l < c := by linarith only [left_margin,hc.1,hδ]
  have upper : c < P t r := by linarith only [right_margin,hc.2,hδ]
  have cont : ContinuousOn (P t) (Icc l r) := fun x hx =>
    (hspace t htT x hx).continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Icc l r) cont (by
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc l r := Ioo_subset_Icc_self hx
    linarith only [slope x hx',hγ])
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hlr.le cont ⟨lower.le,upper.le⟩
  have hxl : l < x := hx.1.lt_of_ne (by
    intro eq
    exact (ne_of_lt lower) ((congrArg (P t) eq).trans he))
  have hxr : x < r := hx.2.lt_of_ne (by
    intro eq
    exact (ne_of_gt upper) ((congrArg (P t) eq.symm).trans he))
  exact ⟨x,⟨⟨hxl,hxr⟩,he⟩,fun y hy =>
    mono.injOn (Ioo_subset_Icc_self hy.1) hx (hy.2.trans he.symm)⟩

end MHDFourCusp.TiltedPressureBracket
#print axioms MHDFourCusp.TiltedPressureBracket.uniform_time
