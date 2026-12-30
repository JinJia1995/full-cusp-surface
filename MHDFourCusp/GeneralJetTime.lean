import MHDFourCusp.GeneralJetLift

/-!
# Commuting two label derivatives through a physical time integral

The evolution estimate works in a Banach space with a product norm.
At each point of the time segment it only needs a smooth germ. The
solution can therefore live on a sloping subgraph.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General.Triple
open Filter Topology Set MeasureTheory
open scoped ContDiff Interval

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {u v x : X}

theorem dir_congr (v : X) (h : f =ᶠ[𝓝 x] g) :
    dir v f =ᶠ[𝓝 x] dir v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact DFunLike.congr_fun hy v

theorem lift_congr (v : X) (h : f =ᶠ[𝓝 x] g) :
    lift v f x = lift v g x :=
  Prod.ext h.eq_of_nhds (Prod.ext (dir_congr v h).eq_of_nhds
    (dir_congr v (dir_congr v h)).eq_of_nhds)

theorem commute (h : ContDiffAt ℝ ∞ f x) (v u : X) :
    dir u (dir v f) x = dir v (dir u f) x := by
  have d := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (v u : X) : dir u (dir v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
    simpa [dir] using DFunLike.congr_fun
      (d.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv u
  rw [he,he,h.isSymmSndFDerivAt (by simp; decide) u v]

theorem lift_derivative (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (v u : X) :
    dir u (lift v f) x = lift v (dir u f) x := by
  have hf := h.self_of_nhds
  have hd := dir_smooth v hf
  have h₂ : dir u (dir v f) =ᶠ[𝓝 x] dir v (dir u f) :=
    h.mono fun _ hy => commute hy v u
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hd.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((dir_smooth v hd).differentiableAt (by simp)).hasFDerivAt)
  change fderiv ℝ (fun y => (f y,dir v f y,dir v (dir v f) y)) x u = _
  rw [hh.fderiv]
  exact Prod.ext rfl (Prod.ext h₂.eq_of_nhds ((commute hd v u).trans
    (dir_congr v h₂).eq_of_nhds))

theorem lift_smooth (v : X) (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (lift v f) x :=
  h.prodMk ((dir_smooth v h).prodMk (dir_smooth v (dir_smooth v h)))

variable {F : ℝ × ℝ → E} {a t C : ℝ}

theorem has_time (h : ∀ᶠ y in 𝓝 (t,a), ContDiffAt ℝ ∞ F y) :
    HasDerivAt (fun s => lift (0,1) F (s,a)) (lift (0,1) (dir (1,0) F) (t,a)) t := by
  rw [← lift_derivative h]
  exact ((lift_smooth _ h.self_of_nhds).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))

theorem time_bound (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ∀ᶠ y in 𝓝 (s,a), ContDiffAt ℝ ∞ F y)
    (hb : ∀ s ∈ Icc 0 t, ‖lift (0,1) (dir (1,0) F) (s,a)‖ ≤ C) :
    ‖lift (0,1) F (t,a) - lift (0,1) F (0,a)‖ ≤ C*t := by
  have hd (s) (hs : s ∈ Icc 0 t) := (has_time (h s hs)).hasDerivWithinAt (s := Icc 0 t)
  have hw := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rwa [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at hw

theorem time_compare [CompleteSpace E] {G : ℝ → Triple E} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ∀ᶠ y in 𝓝 (s,a), ContDiffAt ℝ ∞ F y)
    (hg : IntervalIntegrable G volume 0 t)
    (hb : ∀ s ∈ Icc 0 t, ‖lift (0,1) (dir (1,0) F) (s,a) - G s‖ ≤ C) :
    ‖lift (0,1) F (t,a) - lift (0,1) F (0,a) - (∫ s in (0:ℝ)..t, G s)‖ ≤ C*t := by
  let V := fun s => lift (0,1) (dir (1,0) F) (s,a)
  have hc : ContinuousOn V (Icc 0 t) := by
    intro s hs
    exact ((lift_smooth (0,1) (dir_smooth (1,0) (h s hs).self_of_nhds)).continuousAt.comp
      (f := fun y : ℝ => (y,a)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  have hi : IntervalIntegrable V volume 0 t := hc.intervalIntegrable_of_Icc ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => has_time (h s (by rwa [uIcc_of_le ht] at hs))) hi
  rw [← he,← intervalIntegral.integral_sub hi hg]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => V s - G s) (a := (0:ℝ)) (b := t)
    (fun s hs => hb s (by rw [uIoc_of_le ht] at hs; exact Ioc_subset_Icc_self hs))
  rwa [sub_zero,abs_of_nonneg ht] at hh

end MHDFourCusp.MHD.General.Triple
end

#print axioms MHDFourCusp.MHD.General.Triple.time_compare
