import Mathlib.Analysis.Calculus.Deriv.Pow
import MHDFourCusp.TiltedSpacingTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Set

theorem spacing_taylor_upper_on_segment {f v a : ℝ → ℝ} {r M h : ℝ}
    (hf : ∀ x ∈ Icc 0 r, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Icc 0 r, HasDerivAt v (a x) x)
    (ha : ∀ x ∈ Icc 0 r, a x ≤ M) (hh : h ∈ Icc 0 r) :
    f h ≤ f 0 + v 0 * h + (M/2)*h^2 := by
  let P : ℝ → ℝ := fun x => v x - M*x
  let F : ℝ → ℝ := fun x => f x - v 0*x - (M/2)*x^2
  have hzero : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl, hh.1.trans hh.2⟩
  have dP (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt P (a x - M) x := by
    simpa [P] using (hv x hx).sub ((hasDerivAt_id x).const_mul M)
  have dF (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt F (P x - v 0) x := by
    have hd := ((hf x hx).sub ((hasDerivAt_id x).const_mul (v 0))).sub
      (((hasDerivAt_id x).pow 2).const_mul (M/2))
    convert hd using 1 <;> simp [F, P] <;> ring
  have hP : AntitoneOn P (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    · exact fun x hx => (dP x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dP x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(dP x (interior_subset hx)).deriv]
      exact sub_nonpos.2 (ha x (interior_subset hx))
  have hF : AntitoneOn F (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    · exact fun x hx => (dF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc 0 r := interior_subset hx
      have hPx := hP hzero hx' hx'.1
      have hP0 : P 0 = v 0 := by simp [P]
      rw [(dF x hx').deriv, ← hP0]
      exact sub_nonpos.2 hPx
  have hhF := hF hzero hh hh.1
  dsimp [F] at hhF
  linarith

theorem sqrt_spacing_from_segment_curvature {f v a : ℝ → ℝ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hJ : 0 < f 0) (hJ1 : f 0 ≤ 1)
    (hf : ∀ x ∈ Icc (-r) r, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Icc (-r) r, HasDerivAt v (a x) x)
    (ha : ∀ x ∈ Icc (-r) r, a x ≤ M)
    (hn : ∀ x ∈ Icc (-r) r, 0 ≤ f x) :
    |v 0| ≤ (max 1 r⁻¹ + M/2) * Real.sqrt (f 0) := by
  have plus (x : ℝ) (hx : x ∈ Icc 0 r) : x ∈ Icc (-r) r :=
    ⟨(neg_nonpos.2 hr.le).trans hx.1, hx.2⟩
  have minus (x : ℝ) (hx : x ∈ Icc 0 r) : -x ∈ Icc (-r) r :=
    ⟨neg_le_neg hx.2, (neg_nonpos.2 hx.1).trans hr.le⟩
  apply sqrt_spacing_of_two_sided_taylor (f 0) (v 0) r M hJ hJ1 hr hM
  · intro h hpos hle
    have hh : h ∈ Icc 0 r := ⟨hpos.le,hle⟩
    exact (hn h (plus h hh)).trans
      (spacing_taylor_upper_on_segment (fun x hx => hf x (plus x hx))
        (fun x hx => hv x (plus x hx)) (fun x hx => ha x (plus x hx)) hh)
  · intro h hpos hle
    have hh : h ∈ Icc 0 r := ⟨hpos.le,hle⟩
    have h₁ (x : ℝ) (hx : x ∈ Icc 0 r) :
        HasDerivAt (fun t => f (-t)) (-v (-x)) x := by
      simpa [Function.comp_def] using (hf (-x) (minus x hx)).comp x ((hasDerivAt_id x).neg)
    have h₂ (x : ℝ) (hx : x ∈ Icc 0 r) :
        HasDerivAt (fun t => -v (-t)) (a (-x)) x := by
      simpa [Function.comp_def] using ((hv (-x) (minus x hx)).comp x ((hasDerivAt_id x).neg)).neg
    have hh' := spacing_taylor_upper_on_segment h₁ h₂ (fun x hx => ha (-x) (minus x hx)) hh
    have hnon := hn (-h) (minus h hh)
    simp only [neg_zero, neg_mul] at hh'
    linarith

end MHDFourCusp.MHD.PressureWord.Recovery.Product
