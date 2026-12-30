import MHDFourCusp.GeneralEntranceGauge

/-!
# Separate time and label prices for comparison with a terminal trace
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}


/-- A scalar observation is compared with its one-sided trace. The
two prices are separate because pressure moves much less in time
along a ray than across adjacent labels. -/
theorem compare_tip {f : Point → ℝ} {L M k : ℝ} (hu : u ∈ Ico (t-w) t) (hy : |y-a| ≤ w)
    (hf : ∀ s ∈ Ico (t-w) t, ∀ v : ℝ, |v-a| ≤ w →
      DifferentiableAt ℝ f (s,v) ∧ |Commuted.L f (s,v)| ≤ L ∧ |Mixed.time f (s,v)| ≤ M)
    (hk : Tendsto (fun v => f (v,a)) (𝓝[<] t) (𝓝 k)) :
    |f (u,y)-k| ≤ L*|y-a|+M*(t-u) := by
  have hw := (abs_nonneg _).trans hy
  have mid : |a-a| ≤ w := by simpa using hw
  have label : |f (u,y)-f (u,a)| ≤ L*|y-a| := by
    let I := Icc (a-w) (a+w)
    have test (z) (hz : z ∈ I) :=
      hf u hu z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
    have hd (z) (hz : z ∈ I) : HasDerivWithinAt (fun b => f (u,b)) (Commuted.L f (u,z)) I z :=
      ((test z hz).1.hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z u).prodMk (hasDerivAt_id z))).hasDerivWithinAt
    have h₀ : a ∈ I := ⟨sub_le_self _ hw,le_add_of_nonneg_right hw⟩
    have h₁ : y ∈ I := ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩
    have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by rw [Real.norm_eq_abs]; exact (test z hz).2.1) h₀ h₁
    simpa only [Real.norm_eq_abs] using hh
  apply (abs_sub_le _ (f (u,a)) _).trans
  refine add_le_add label ?_
  have top : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := f (u,a))).sub hk).abs
    (tendsto_const_nhds.mul (top.sub_const u)) ?_
  filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
  have test (s) (hs : s ∈ Icc u v) := hf s ⟨hu.1.trans hs.1,hs.2.trans_lt hv.2⟩ _ mid
  have hd (s) (hs : s ∈ Icc u v) :
      HasDerivWithinAt (fun r => f (r,a)) (Mixed.time f (s,a)) (Icc u v) s :=
    ((test s hs).1.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s a))).hasDerivWithinAt
  have step := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by rw [Real.norm_eq_abs]; exact (test s hs).2.2)
    (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1.le)] at step
  exact (abs_sub_comm _ _).le.trans step

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.compare_tip
