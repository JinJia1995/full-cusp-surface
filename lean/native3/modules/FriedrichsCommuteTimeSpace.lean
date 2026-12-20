import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Cusp.LocalConstruction
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On an open time interval, commute a spatial derivative with the
time equation via the integral identity. The needed domination is
only on a compact time-space box. -/
theorem derivative_time_of_spatial_derivative
    (s : Set ℝ) (hs : IsOpen s) (hconv : Convex ℝ s) (t₀ : ℝ) (ht₀ : t₀ ∈ s)
    (F a : ℝ × X → E) (D b : ℝ × X → X →L[ℝ] E)
    (ha : ContinuousOn a (s ×ˢ univ)) (hb : ContinuousOn b (s ×ˢ univ))
    (hTime : ∀ t ∈ s, ∀ x, HasDerivAt (fun w => F (w,x)) (a (t,x)) t)
    (hSpace : ∀ t ∈ s, ∀ x, HasFDerivAt (fun y => F (t,y)) (D (t,x)) x)
    (hASpace : ∀ t ∈ s, ∀ x, HasFDerivAt (fun y => a (t,y)) (b (t,x)) x) :
    ∀ t ∈ s, ∀ x, HasDerivAt (fun w => D (w,x)) (b (t,x)) t := by
  have hI (f : ℝ × X → E) (hf : ContinuousOn f (s ×ˢ univ)) (x : X) :
      ContinuousOn (fun t => f (t,x)) s :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,mem_univ _⟩)
  have hIb (x : X) : ContinuousOn (fun t => b (t,x)) s :=
    hb.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,mem_univ _⟩)
  have hseg (t : ℝ) (ht : t ∈ s) : uIcc t₀ t ⊆ s :=
    (convex_iff_ordConnected.mp hconv).uIcc_subset ht₀ ht
  have hIa (x : X) : ContinuousOn (fun t => a (t,x)) s := hI a ha x
  have hInt (x : X) (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun w => ∫ z in t₀..w, a (z,x)) (a (t,x)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (((hIa x).mono (hseg t ht)).intervalIntegrable)
      ((hIa x).stronglyMeasurableAtFilter hs t ht) ((hIa x t ht).continuousAt (hs.mem_nhds ht))
  have hIdentity (t : ℝ) (ht : t ∈ s) (x : X) :
      F (t,x) = F (t₀,x) + ∫ z in t₀..t, a (z,x) := by
    have hi (w : ℝ) (hw : w ∈ s) := (hasDerivAt_const w (F (t₀,x))).add (hInt x w hw)
    exact (hs.eqOn_of_deriv_eq hconv.isPreconnected
      (fun w hw => (hTime w hw x).differentiableAt.differentiableWithinAt)
      (fun w hw => (hi w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [(hTime w hw x).deriv,(hi w hw).deriv,zero_add])
      ht₀ (by simp)) ht
  have hBD (x : X) (t : ℝ) (ht : t ∈ s) :
      HasFDerivAt (fun y => ∫ w in t₀..t, a (w,y)) (∫ w in t₀..t, b (w,x)) x := by
    let K : Set (ℝ × X) := uIcc t₀ t ×ˢ Metric.closedBall x 1
    have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall _ _)
    have hsub : K ⊆ s ×ˢ univ := fun y hy => ⟨hseg t ht hy.1,mem_univ _⟩
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn ((hb.mono hsub).norm)).bddAbove
    have hbound (w : ℝ) (hw : w ∈ uIoc t₀ t) (y : X) (hy : y ∈ Metric.ball x 1) :
        ‖b (w,y)‖ ≤ C :=
      hC ⟨(w,y),⟨uIoc_subset_uIcc hw,Metric.ball_subset_closedBall hy⟩,rfl⟩
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y w => a (w,y))
      (F' := fun y w => b (w,y)) (μ := volume) (a := t₀) (b := t) (x₀ := x) (ε := 1) (bound := fun _ => C)
      (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y => ((hIa y).mono (hseg t ht)).aestronglyMeasurable
        measurableSet_uIcc |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · exact ((hIa x).mono (hseg t ht)).intervalIntegrable
    · exact ((hIb x).mono (hseg t ht)).aestronglyMeasurable
        measurableSet_uIcc |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
      exact hbound w hw
    · exact intervalIntegrable_const
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
      exact fun y _ => hASpace w (hseg t ht (uIoc_subset_uIcc hw)) y
  have hDI (t : ℝ) (ht : t ∈ s) (x : X) :
      D (t,x) = D (t₀,x) + ∫ w in t₀..t, b (w,x) := by
    have hi := (hSpace t₀ ht₀ x).add (hBD x t ht)
    have he : (fun y => F (t,y)) = fun y => F (t₀,y) + ∫ w in t₀..t, a (w,y) :=
      funext (hIdentity t ht)
    exact (hSpace t ht x).fderiv.symm.trans ((congrArg (fun g => fderiv ℝ g x) he).trans hi.fderiv)
  intro t ht x
  have hu := intervalIntegral.integral_hasDerivAt_right
    (((hIb x).mono (hseg t ht)).intervalIntegrable)
    ((hIb x).stronglyMeasurableAtFilter hs t ht) ((hIb x t ht).continuousAt (hs.mem_nhds ht))
  have hd := (hasDerivAt_const t (D (t₀,x))).add hu
  rw [zero_add] at hd
  exact hd.congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds ht) (fun w hw => hDI w hw x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.derivative_time_of_spatial_derivative
