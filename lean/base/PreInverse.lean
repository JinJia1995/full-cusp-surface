import PlaneOuter

/-!
# The plane characteristic map before first compression

The minimum of the speed derivative controls the spacing at positive
times. At negative times the upper bound on that derivative gives the
required lower bound instead. At each fixed time the lower bound is
uniform in the initial position, so the image contains every real point.
-/
namespace Cusp.SimpleWave
open Set Plane

variable {w : ℝ → ℝ} {x₀ b s : ℝ}

theorem pre_inverse (wave : Plane.Compression w x₀) (hb : 0 < b)
    (upper : ∀ x, b * deriv w x ≤ 1) (hs : s ∈ Ioo (-b) (Plane.T w x₀)) :
    Function.Bijective (Plane.X w s) ∧ ∀ x, 0 < 1+s*deriv w x := by
  obtain ⟨c,hc,lower⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ deriv (X w s) x := by
    rcases le_or_gt 0 s with pos | neg
    · exact ⟨1-s/T w x₀,sub_pos.mpr ((div_lt_one wave.time_pos).mpr hs.2),
        wave.spacing_lower pos⟩
    · refine ⟨(b+s)/b,div_pos (by linarith only [hs.1]) hb,?_⟩
      intro x
      rw [(wave.hasDerivAt_X s x).deriv,div_le_iff₀ hb]
      linarith only [mul_le_mul_of_nonpos_left (upper x) neg.le]
  have pos (x : ℝ) : 0 < deriv (X w s) x := hc.trans_le (lower x)
  refine ⟨⟨(strictMono_of_deriv_pos pos).injective,?_⟩,?_⟩
  · have hd : Differentiable ℝ (X w s) :=
      fun x => (wave.hasDerivAt_X s x).differentiableAt
    have expand (x y : ℝ) (h : x ≤ y) : c*(y-x) ≤ X w s y - X w s x :=
      (convex_Icc (𝕜 := ℝ) x y).mul_sub_le_image_sub_of_le_deriv
        hd.continuous.continuousOn hd.differentiableOn (fun z _ => lower z)
        x (left_mem_Icc.mpr h) y (right_mem_Icc.mpr h) h
    intro p
    let d := |p-X w s 0|/c
    have hd₀ : 0 ≤ d := div_nonneg (abs_nonneg _) hc.le
    have eq : d*c = |p-X w s 0| := div_mul_cancel₀ _ hc.ne'
    have left : X w s (-d) ≤ p := by
      linarith only [expand (-d) 0 (neg_nonpos.mpr hd₀),eq,neg_le_abs (p-X w s 0)]
    have right : p ≤ X w s d := by
      linarith only [expand 0 d hd₀,eq,le_abs_self (p-X w s 0)]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hd₀) hd.continuous.continuousOn
      (show p ∈ Icc (X w s (-d)) (X w s d) from ⟨left,right⟩)
    exact ⟨x,hx⟩
  · intro x
    rw [← (wave.hasDerivAt_X s x).deriv]
    exact pos x

end Cusp.SimpleWave
