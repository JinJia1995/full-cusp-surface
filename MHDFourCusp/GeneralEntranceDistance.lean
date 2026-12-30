import MHDFourCusp.GeneralEntranceWindows

/-!
# Physical distance of an incoming characteristic band from its terminal longitude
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
variable {c : PlaneBounds} {b ε ρ l B w u y : ℝ} {φ : ℝ → State}
    {R G : ℝ → ℝ} {U : Profile} {a t x : Family → ℝ}
    {d : Family → Localization.Profile} {i : Family}

/-- A bound on the travel from the minimizing label to the actual
terminal longitude. The endpoint itself need not lie in the plane domain. -/
theorem PlaneResult.central_distance (p : PlaneResult b φ ε ρ c d t a x l R G U)
    (hu : u ∈ Ico 0 (t i)) (ha : |a i| ≤ c.A) :
    |X U i (u,a i)-x i| ≤ 2*(t i-u) := by
  let Y := X U i
  have face := p.actual.face i
  have lim : Tendsto (fun v => Y (v,a i)) (𝓝[<] (t i)) (𝓝 (x i)) :=
    (continuous_snd.tendsto (t i,x i)).comp face.singular.1
  have top : Tendsto id (𝓝[<] (t i)) (𝓝 (t i)) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub lim).abs
    (tendsto_const_nhds.mul (top.sub_const u)) ?_
  filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
  have att (s : ℝ) (hs : s ∈ Icc u v) :=
    face.attained s _ ⟨hu.1.trans hs.1,hs.2.trans_lt hv.2⟩ ha
  have hd (s : ℝ) (hs : s ∈ Icc u v) :
      HasDerivWithinAt (fun r => Y (r,a i)) (fderiv ℝ Y (s,a i) (1,0)) (Icc u v) s :=
    ((att s hs).characteristic.diff.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (a i)))).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Icc u v) : ‖fderiv ℝ Y (s,a i) (1,0)‖ ≤ 2 := by
    rw [Real.norm_eq_abs,(att s hs).characteristic.flow.self_of_nhds]
    exact (p.actual.background.bound i _ (att s hs).below).le
  have step := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1.le)] at step
  exact (abs_sub_comm _ _).le.trans step

theorem PlaneResult.label_distance (p : PlaneResult b φ ε ρ c d t a x l R G U)
    (hw : |a i|+w ≤ c.A) (hu : u ∈ Ico 0 (t i)) (hy : |y-a i| ≤ w)
    (upper : ∀ z, |z| ≤ c.A → |spacing (X U i) (u,z)| ≤ B) :
    |X U i (u,y)-X U i (u,a i)| ≤ B*|y-a i| := by
  let Y := X U i
  let I := Icc (a i-w) (a i+w)
  have inside (z) (hz : z ∈ I) : |z| ≤ c.A := by
    have h : |z-a i| ≤ w := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    linarith only [abs_sub_abs_le_abs_sub z (a i),h,hw]
  have hd (z) (hz : z ∈ I) :
      HasDerivWithinAt (fun h => Y (u,h)) (spacing Y (u,z)) I z :=
    (((p.actual.face i).attained _ _ hu (inside z hz)).characteristic.diff.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z u).prodMk (hasDerivAt_id z))).hasDerivWithinAt
  have hp := (abs_nonneg _).trans hy
  have h₀ : a i ∈ I := ⟨sub_le_self _ hp,le_add_of_nonneg_right hp⟩
  have h₁ : y ∈ I := ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun z hz => by rw [Real.norm_eq_abs]; exact upper z (inside z hz)) h₀ h₁
  simpa only [Real.norm_eq_abs] using hh

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneResult.central_distance
#print axioms MHDFourCusp.MHD.General.PlaneResult.label_distance
