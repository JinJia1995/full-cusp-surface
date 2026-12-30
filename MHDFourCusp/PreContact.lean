import MHDFourCusp.BroadGraph
import MHDFourCusp.FirstContact

/-!
# Exclusion on subgraphs

The time of a point of the i-th strip is compared only with its own
predicted time. Even if another strip has a much earlier first time,
the argument applies without any restriction to a common time slab.
-/
set_option autoImplicit false
namespace MHDFourCusp.PlaneRoof
open Filter Set
open scoped Topology
noncomputable section

variable {ι : Type} {T X : ι → ℝ} {b L r : ℝ} {R : ℝ → ℝ}

theorem Graph.before (h : Graph T X b L r R) (i : ι)
    {t x δ C : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ C) (hw : 8*C + 2*δ ≤ r)
    (ht : t ≤ R x) (hx : |x-X i| ≤ 7/4 * |t - (T i + δ)| + C) :
    t ≤ T i := by
  have hr : 0 ≤ r := by linarith
  have hz := h.plateau i (X i) (by simpa using hr)
  have hs := h.slope x (X i)
  rw [hz] at hs
  by_contra! hn
  have : |x-X i| ≤ r := by
    rcases le_total (t - (T i + δ)) 0 with hl|hl
    · rw [abs_of_nonpos hl] at hx
      linarith
    · rw [abs_of_nonneg hl] at hx
      linarith
  rw [h.plateau i x this] at ht
  exact hn.not_le ht

/-- Both estimates apply to the same spacing. The late bound has a
quadratic error which allows δ to be fixed before ε. -/
theorem spacing_lower {t t₀ δ k C D η ε σ a a₀ J H : ℝ}
    (hk : 0 < k) (he : 0 < ε) (hη : 0 ≤ η)
    (ht : t ≤ t₀ - δ) (hclock : ε * k * (t₀-σ) = 1)
    (hearly : 1 ≤ k*(H-σ)-C) (hlate : D*ε ≤ k*δ/2)
    (coarse : 1 - ε*t*k - C*ε ≤ J)
    (localBound : -H ≤ t-t₀ → η*(a-a₀)^2 - ε*k*(t-t₀) - D*ε^2 ≤ J) :
    ε * min 1 (k*δ/2) ≤ J := by
  rcases le_total (t-t₀) (-H) with h|h
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le).trans
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos he hk).le,
      mul_le_mul_of_nonneg_left hearly he.le, hclock,coarse]
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le).trans
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos he hk).le,
      mul_le_mul_of_nonneg_left hlate he.le,localBound h, mul_nonneg hη (sq_nonneg (a-a₀))]

open Family

/-- The same graph excludes premature contact at every point in all four
strips. The constants σ and ξ include the finite-time interaction. -/
theorem pre_contact (σ ξ : Family → ℝ) {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ R : ℝ → ℝ, Cauchy.Admissible (fun x _ => R x) ∧
      (∀ x, rightFast.τ/2/ε ≤ R x ∧ R x ≤ 2*leftFast.τ/ε) ∧
      (∀ (i : Family) (t x : ℝ), t ≤ R x →
        |x - (i.c*(i.τ/ε + σ i) + ξ i)| ≤ 7/4*|t-(i.τ/ε+σ i)|+C →
        t ≤ i.τ/ε + σ i - δ) := by
  obtain ⟨r,hr,h⟩ := corrected_graph σ ξ δ
  have ht : Tendsto (fun ε : ℝ => (8*C + 2*δ)*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id : Continuous
      (fun ε : ℝ => (8*C + 2*δ)*ε)).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [h,ht.eventually (gt_mem_nhds hr),self_mem_nhdsWithin] with ε hε hrε he
  change 0 < ε at he
  obtain ⟨R,hR,ha⟩ := hε
  refine ⟨R,ha,hR.bounds,?_⟩
  intro i t x htx hx
  exact hR.before i hd.le hc ((le_div_iff₀ he).mpr hrε.le) htx (by simpa using hx)

end
end MHDFourCusp.PlaneRoof
