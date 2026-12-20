import FiberShape

/-!
# Longitudinal distance on a regular slice

Before the first contact the spacing has a positive contribution from
the time remaining. We integrate the two bounds by subtracting their
primitives. This keeps the linear term and the factor 1/3 in the cubic
term on both sides of the distinguished label.
-/
namespace Cusp.SimpleWave
open Set

theorem cubic_distance {A B c d r u : ℝ} {f : ℝ → ℝ} (hu : u ∈ Icc (-r) r)
    (h : ∀ p ∈ Icc (-r) r, ∃ J : ℝ, HasDerivAt f J p ∧
      A*(p-u)^2+c ≤ J ∧ J ≤ B*(p-u)^2+d)
    (p : ℝ) (hp : p ∈ Icc (-r) r) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    A/3*|p-u|^3+c*|p-u| ≤ |f p-f u| ∧ |f p-f u| ≤ B/3*|p-u|^3+d*|p-u| := by
  let q (a b x : ℝ) := a/3*(x-u)^3+b*(x-u)
  have dq (a b x : ℝ) : HasDerivAt (q a b) (a*(x-u)^2+b) x := by
    have dx := (hasDerivAt_id' x).sub_const u
    convert (((dx.pow 3).const_mul (a/3)).add (dx.const_mul b)) using 1
    norm_num
    ring
  have compare (g : ℝ → ℝ)
      (dg : ∀ x ∈ Icc (-r) r, ∃ J : ℝ, HasDerivAt g J x ∧ 0 ≤ J) :
      MonotoneOn g (Icc (-r) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (dg x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      exact (dg x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨J,dJ,hJ⟩ := dg x (interior_subset hx)
      rwa [dJ.deriv]
  have lo : MonotoneOn (fun x => f x-q A c x) (Icc (-r) r) := by
    apply compare
    intro x hx
    obtain ⟨J,dJ,hJ,_⟩ := h x hx
    exact ⟨_,dJ.sub (dq A c x),sub_nonneg.mpr hJ⟩
  have hi : MonotoneOn (fun x => q B d x-f x) (Icc (-r) r) := by
    apply compare
    intro x hx
    obtain ⟨J,dJ,_,hJ⟩ := h x hx
    exact ⟨_,(dq B d x).sub dJ,sub_nonneg.mpr hJ⟩
  have mono : MonotoneOn f (Icc (-r) r) := by
    apply compare
    intro x hx
    obtain ⟨J,dJ,hJ,_⟩ := h x hx
    exact ⟨J,dJ,(add_nonneg (mul_nonneg hA (sq_nonneg _)) hc).trans hJ⟩
  rcases le_total u p with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg (sub_nonneg.mpr (mono hu hp hle))]
    have h₁ := lo hu hp hle
    have h₂ := hi hu hp hle
    dsimp [q] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonpos (sub_nonpos.mpr (mono hp hu hle))]
    have h₁ := lo hp hu hle
    have h₂ := hi hp hu hle
    dsimp [q] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]

end Cusp.SimpleWave
