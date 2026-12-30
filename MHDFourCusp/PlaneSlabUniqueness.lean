import MHDFourCusp.PlaneUniqueness

/-!
# Two-sided domain of dependence on a plane slab

The backward-cone estimate is stated for positive time. Simultaneous
reflection of time and position preserves the plane equations: each
first derivative changes sign. This also gives the forward cone from
a point of negative time, with the same spatial base at time zero.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.PlaneRays
open Set Filter Topology MHD MHD.PlaneBlock PlaneFlow
open MHD.PlaneEquations (SolutionAt)
open scoped ContDiff

variable {U V : Profile} {b r t x D : ℝ} {z : Point}

/-- Reflection preserves each of the plane constraints and the four equations. -/
theorem reflected_solution (h : SolutionAt b U (-z)) :
    SolutionAt b (fun w => U (-w)) z := by
  have hn : ContinuousAt (fun w : Point => -w) z := continuousAt_id.neg
  have hp : ∀ᶠ w in 𝓝 z, Plane b (U (-w)) := hn.tendsto.eventually h.plane
  refine ⟨h.smooth.comp z contDiffAt_id.neg,h.admissible,hp,?_⟩
  filter_upwards [hn.tendsto.eventually h.near] with w hw
  have he (a : Point) : fderiv ℝ (fun q => U (-q)) w a = -fderiv ℝ U (-w) a := by
    have hd := hw.diff.hasFDerivAt.comp w (hasFDerivAt_id (𝕜 := ℝ) w).neg
    rw [show (fun q => U (-q)) = U ∘ (fun q => -q) from rfl, hd.fderiv]
    simp
  have ht := hw.plane.self_of_nhds
  rw [he,he]
  apply (reduced_iff ht (tangent.neg_mem (derivative_tangent hw.diff hw.plane _))
    (tangent.neg_mem (derivative_tangent hw.diff hw.plane _))).mp
  rw [map_neg,← neg_add, (reduced_iff ht (derivative_tangent hw.diff hw.plane _)
    (derivative_tangent hw.diff hw.plane _)).mpr hw.system.self_of_nhds, neg_zero]

theorem slab_background (hU : ∀ z : Point, |z.1| < r → SolutionAt b U z)
    (sU : ContDiff ℝ ∞ U) (vU : ∀ i (z : Point), |z.1| < r → |eigenvalue i (U z)| < 2) :
    Background (fun _ => r) U b univ := by
  have hh (z : Point) (hz : Below (fun _ => r) z) : |z.1| < r := by
    rw [abs_of_nonneg hz.1]
    exact hz.2
  refine ⟨?_,fun z hz => hU z (hh z hz),fun _ _ => Eventually.of_forall fun _ =>
    sU.contDiffAt,fun _ _ => mem_univ _,fun i z hz => vU i z (hh z hz)⟩
  intro y w
  rw [sub_self]
  positivity

private theorem positive_agree (hU : ∀ z : Point, |z.1| < r → SolutionAt b U z)
    (hV : ∀ z : Point, |z.1| < r → SolutionAt b V z)
    (sU : ContDiff ℝ ∞ U) (sV : ContDiff ℝ ∞ V)
    (vU : ∀ i (z : Point), |z.1| < r → |eigenvalue i (U z)| < 2)
    (vV : ∀ i (z : Point), |z.1| < r → |eigenvalue i (V z)| < 2)
    (ht : 0 ≤ t) (hr : t < r)
    (hi : ∀ y ∈ Icc (x - 2*t) (x + 2*t), U (0,y) = V (0,y)) : U (t,x) = V (t,x) := by
  apply (slab_background hU sU vU).agree (slab_background hV sV vV) ⟨ht,hr⟩ ⟨ht,hr⟩
  intro y hy
  have hxy : |y-x| ≤ 2*t := by
    simpa only [sub_zero] using hy.2
  exact hi y ⟨by linarith [(abs_le.mp hxy).1],by linarith [(abs_le.mp hxy).2]⟩

/-- The only speed bound used is the strict inequality with 2. The two
solutions may have different ranges in the oblique region. -/
theorem slab_agree (hU : ∀ z : Point, |z.1| < r → SolutionAt b U z)
    (hV : ∀ z : Point, |z.1| < r → SolutionAt b V z)
    (sU : ContDiff ℝ ∞ U) (sV : ContDiff ℝ ∞ V)
    (vU : ∀ i (z : Point), |z.1| < r → |eigenvalue i (U z)| < 2)
    (vV : ∀ i (z : Point), |z.1| < r → |eigenvalue i (V z)| < 2)
    (ht : |t| < r)
    (hi : ∀ y ∈ Icc (x - 2*|t|) (x + 2*|t|), U (0,y) = V (0,y)) :
    U (t,x) = V (t,x) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht hi
    exact positive_agree hU hV sU sV vU vV h ht hi
  rw [abs_of_nonpos h] at ht hi
  have hn (z : Point) (hz : |z.1| < r) : |(-z).1| < r := by simpa
  have ha := positive_agree (t := -t) (x := -x) (b := b)
    (U := fun w => U (-w)) (V := fun w => V (-w))
    (fun z hz => reflected_solution (hU _ (hn z hz)))
    (fun z hz => reflected_solution (hV _ (hn z hz)))
    (sU.comp contDiff_id.neg) (sV.comp contDiff_id.neg)
    (fun i z hz => vU i _ (hn z hz)) (fun i z hz => vV i _ (hn z hz))
    (neg_nonneg.mpr h) ht (by
      intro y hy
      have hy' : -y ∈ Icc (x - 2*(-t)) (x + 2*(-t)) :=
        ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simpa using hi (-y) hy')
  simpa using ha

theorem rest_solution (z : Point) : SolutionAt 1 (fun _ => rest) z := by
  refine ⟨contDiffAt_const,rest_oblique,Eventually.of_forall fun _ => ?_,
    Eventually.of_forall fun _ => ?_⟩
  · simp [Plane]
  · simp [action]

theorem rest_speed (i : Family) : |eigenvalue i rest| < 2 := by
  rw [eigenvalue_rest,i.abs_c,Family.speed]
  rcases i.branch_cases with h | h <;> rw [h] <;> linarith [Family.d_upper]

theorem slab_rest (hU : ∀ z : Point, |z.1| < r → SolutionAt 1 U z)
    (sU : ContDiff ℝ ∞ U) (vU : ∀ i (z : Point), |z.1| < r → |eigenvalue i (U z)| < 2)
    (ht : |t| < r) (hi : ∀ y ∈ Icc (x - 2*|t|) (x + 2*|t|), U (0,y) = rest) :
    U (t,x) = rest :=
  slab_agree (V := fun _ => rest) hU (fun z _ => rest_solution z) sU contDiff_const
    vU (fun i _ _ => rest_speed i) ht hi

/-- Compactly supported perturbations remain supported in the enlarged interval. -/
theorem slab_tail (hU : ∀ z : Point, |z.1| < r → SolutionAt 1 U z)
    (sU : ContDiff ℝ ∞ U) (vU : ∀ i (z : Point), |z.1| < r → |eigenvalue i (U z)| < 2)
    (hi : ∀ y, D ≤ |y| → U (0,y) = rest) (ht : |t| < r)
    (hx : D + 2*|t| ≤ |x|) : U (t,x) = rest := by
  apply slab_rest hU sU vU ht
  intro y hy
  apply hi
  have hxy : |x-y| ≤ 2*|t| := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

end MHDFourCusp.PlaneRays
end
