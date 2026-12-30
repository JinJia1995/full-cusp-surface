import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! A first-jet gluing lemma for switching the solution across a graph.
It does not use agreement in either adjacent open space-time region. -/

set_option autoImplicit false
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff

namespace MHDFourCusp.TiltedSeam

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_piecewise {S : Set E} [DecidablePred (· ∈ S)]
    {u v : E → F} {x : E} {A : E →L[ℝ] F}
    (hu : HasFDerivAt u A x) (hv : HasFDerivAt v A x) (h : u x = v x) :
    HasFDerivAt (S.piecewise u v) A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hu hv ⊢
  apply isLittleO_iff.mpr
  intro c hc
  have ex : S.piecewise u v x = u x := by
    by_cases hx : x ∈ S <;> simp [Set.piecewise,hx,h]
  filter_upwards [isLittleO_iff.mp hu hc,isLittleO_iff.mp hv hc] with y hy hy'
  by_cases hxy : x + y ∈ S
  · simpa only [ex,piecewise_eq_of_mem S _ _ hxy] using hy
  · rw [piecewise_eq_of_not_mem S _ _ hxy,ex,h]
    exact hy'

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousAt_piecewise {S : Set E} [DecidablePred (· ∈ S)]
    {u v : E → F} {x : E}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : u x = v x) :
    ContinuousAt (S.piecewise u v) x := by
  rw [Metric.continuousAt_iff] at hu hv ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hu ε hε
  obtain ⟨δ', hδ', H'⟩ := hv ε hε
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro y hy
  have ex : S.piecewise u v x = u x := by
    by_cases hx : x ∈ S <;> simp [Set.piecewise,hx,h]
  rw [ex]
  by_cases hxy : y ∈ S
  · rw [piecewise_eq_of_mem S _ _ hxy]
    exact H (hy.trans_le (min_le_left _ _))
  · rw [piecewise_eq_of_not_mem S _ _ hxy,h]
    exact H' (hy.trans_le (min_le_right _ _))

/-- The piecewise classical field is C¹ in any open neighborhood on
which both sides have C¹ representatives and the two first jets agree
at the zero level of the clock. -/
theorem contDiffOn_cut {W : Set E} (hW : IsOpen W)
    {a : E → ℝ} (ha : Continuous a)
    {u v : E → F} (hu : ContDiffOn ℝ 1 u W) (hv : ContDiffOn ℝ 1 v W)
    (hseam : ∀ x ∈ W, a x = 0 → u x = v x ∧ fderiv ℝ u x = fderiv ℝ v x) :
    ContDiffOn ℝ 1 (({x | a x < 0} : Set E).piecewise u v) W := by
  classical
  let S := {x | a x < 0}
  let f := S.piecewise u v
  let DF := S.piecewise (fderiv ℝ u) (fderiv ℝ v)
  change ContDiffOn ℝ 1 f W
  have low (x : E) (hx : a x < 0) : f =ᶠ[𝓝 x] u := by
    filter_upwards [(isOpen_lt ha continuous_const).mem_nhds hx] with y hy
    exact piecewise_eq_of_mem S _ _ hy
  have high (x : E) (hx : 0 < a x) : f =ᶠ[𝓝 x] v := by
    filter_upwards [(isOpen_lt continuous_const ha).mem_nhds hx] with y hy
    exact piecewise_eq_of_not_mem S _ _ (not_lt_of_ge hy.le)
  have hDF (x : E) (hx : x ∈ W) : HasFDerivAt f (DF x) x := by
    have du := ((hu x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have dv := ((hv x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    rcases lt_trichotomy (a x) 0 with hn | hz | hp
    · rw [show DF x = fderiv ℝ u x from piecewise_eq_of_mem S _ _ hn]
      exact du.hasFDerivAt.congr_of_eventuallyEq (low x hn)
    · obtain ⟨ht,hd⟩ := hseam x hx hz
      have hnot : x ∉ S := by simp [S,hz]
      rw [show DF x = fderiv ℝ v x from piecewise_eq_of_not_mem S _ _ hnot]
      exact hasFDerivAt_piecewise (hd ▸ du.hasFDerivAt) dv.hasFDerivAt ht
    · rw [show DF x = fderiv ℝ v x from piecewise_eq_of_not_mem S _ _ (not_lt_of_ge hp.le)]
      exact dv.hasFDerivAt.congr_of_eventuallyEq (high x hp)
  have cu := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hW).mp
    (show ContDiffOn ℝ (0 + 1) u W from hu)
  have cv := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hW).mp
    (show ContDiffOn ℝ (0 + 1) v W from hv)
  change ContDiffOn ℝ (0 + 1) f W
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hW).mpr ⟨?_,by simp,?_⟩
  · exact fun x hx => (hDF x hx).differentiableAt.differentiableWithinAt
  · apply contDiffOn_zero.mpr
    intro x hx
    have cu' := (cu.2.2.continuousOn x hx).continuousAt (hW.mem_nhds hx)
    have cv' := (cv.2.2.continuousOn x hx).continuousAt (hW.mem_nhds hx)
    have cDF : ContinuousAt DF x := by
      rcases lt_trichotomy (a x) 0 with hn | hz | hp
      · apply cu'.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt ha continuous_const).mem_nhds hn] with y hy
        exact piecewise_eq_of_mem S _ _ hy
      · exact continuousAt_piecewise cu' cv' (hseam x hx hz).2
      · apply cv'.congr_of_eventuallyEq
        filter_upwards [(isOpen_lt continuous_const ha).mem_nhds hp] with y hy
        exact piecewise_eq_of_not_mem S _ _ (not_lt_of_ge hy.le)
    have ee : fderiv ℝ f =ᶠ[𝓝 x] DF := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact (hDF y hy).fderiv
    exact (cDF.congr_of_eventuallyEq ee).continuousWithinAt

end MHDFourCusp.TiltedSeam

#print axioms MHDFourCusp.TiltedSeam.hasFDerivAt_piecewise
#print axioms MHDFourCusp.TiltedSeam.continuousAt_piecewise

#print axioms MHDFourCusp.TiltedSeam.contDiffOn_cut
