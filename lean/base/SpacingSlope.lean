import SquareRoot

/-!
# A spacing estimate on a line segment

Test the spacing at distance δ√(f 0) in each direction. Since the
central value is at most one, both tests stay on the given segment.
Only the derivatives along this line enter the estimate.
-/

namespace Cusp.StripNorm
open Set

variable {f g : ℝ → ℝ} {δ Q : ℝ}

theorem spacing_slope (hj : 0 < f 0) (h1 : f 0 ≤ 1) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hf : ∀ s ∈ Icc (-δ) δ, 0 ≤ f s)
    (h : ∀ s ∈ Icc (-δ) δ, HasDerivAt f (g s) s ∧ ∃ a, HasDerivAt g a s ∧ |a| ≤ Q) :
    |g 0| ≤ (1 / δ + Q * δ) * Real.sqrt (f 0) := by
  let l := δ * Real.sqrt (f 0)
  have hl : 0 < l := mul_pos hδ (Real.sqrt_pos.mpr hj)
  have hle : l ≤ δ := mul_le_of_le_one_right hδ.le (Real.sqrt_le_one.mpr h1)
  have hpos (s : ℝ) (hs : s ∈ Icc 0 l) : s ∈ Icc (-δ) δ :=
    ⟨(neg_nonpos.mpr hδ.le).trans hs.1, hs.2.trans hle⟩
  have hneg (s : ℝ) (hs : s ∈ Icc 0 l) : -s ∈ Icc (-δ) δ :=
    ⟨neg_le_neg (hs.2.trans hle), (neg_nonpos.mpr hs.1).trans hδ.le⟩
  have hg (s : ℝ) (hs : s ∈ Icc (-δ) δ) :
      HasDerivAt g (deriv g s) s ∧ deriv g s ≤ Q := by
    obtain ⟨a,ha,haQ⟩ := (h s hs).2
    rw [ha.deriv]
    exact ⟨ha, (le_abs_self _).trans haQ⟩
  have hp := SquareRoot.taylor_upper (f := f) (g := g) (k := deriv g) hl
    (fun s hs => (h s (hpos s hs)).1)
    (fun s hs => (hg s (hpos s hs)).1)
    (fun s hs => (hg s (hpos s (Ioo_subset_Icc_self hs))).2)
  have hm := SquareRoot.taylor_upper (f := fun s => f (-s)) (g := fun s => -g (-s))
    (k := fun s => deriv g (-s)) hl
    (fun s hs => by
      simpa using (h (-s) (hneg s hs)).1.comp s (hasDerivAt_id' s).neg)
    (fun s hs => by
      simpa using ((hg (-s) (hneg s hs)).1.comp s (hasDerivAt_id' s).neg).neg)
    (fun s hs => (hg (-s) (hneg s (Ioo_subset_Icc_self hs))).2)
  simp only [neg_zero] at hm
  have he : l * ((1 / δ + Q * δ) * Real.sqrt (f 0)) = f 0 + Q * l ^ 2 := by
    unfold l
    calc
      _ = (δ * (1 / δ)) * (Real.sqrt (f 0)) ^ 2 + Q * (δ * Real.sqrt (f 0)) ^ 2 := by ring
      _ = _ := by rw [mul_one_div_cancel hδ.ne', one_mul, Real.sq_sqrt hj.le]
  have hq := mul_nonneg hQ (sq_nonneg l)
  apply le_of_mul_le_mul_left _ hl
  rw [he, show l * |g 0| = |l * g 0| by rw [abs_mul, abs_of_pos hl]]
  exact abs_le.mpr ⟨by linarith only [hp, hf l (hpos l ⟨hl.le,le_rfl⟩), hq],
    by linarith only [hm, hf (-l) (hneg l ⟨hl.le,le_rfl⟩), hq]⟩

end Cusp.StripNorm
