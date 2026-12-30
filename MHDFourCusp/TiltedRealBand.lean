import MHDFourCusp.TiltedChartPressureWindow
import MHDFourCusp.TiltedVectorGraph
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The raised cut uses the genuine pressure chart in the middle
and the old Cauchy solution in both regular collars. The collars
cover the whole vertical distance by which the cut was lowered.
No uniform Cartesian-time prefix is needed in the middle. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter
open scoped Topology
open PressureRows (Chart label db)
open PressureRows.Chart (restartRayAt pressure_window_of_chart)

theorem event_label (s : ℝ) (x : Space) : label (event s x) = x 0 := by
  simp [label,Cartesian.longitudinal,event,map_add,map_smul,PressureRows.label_t,
    Cartesian.spatial,Divergence.dt,Cartesian.e]

/-- All points of a tapered cut are represented either by the actual
tilted chart or by the regular old collar. In the middle, a label
representing the physical point is returned, not just its membership. -/
theorem tapered_chart_band {Covered : Divergence.Point → Prop}
    (q : Space → Chart) (R S : Space → ℝ)
    (a Xl Xr W l r c M : ℝ) (_hW : 0 < W) (hlr : l < r) (hM : 0 < M)
    (hR : ∀ x, a ≤ R x ∧ R x ≤ S x)
    (hL : ∀ x, x 0 ∈ Icc (Xl-W) (Xl+W) → ∀ t ∈ Icc a (S x), Covered (event t x))
    (hU : ∀ x, x 0 ∈ Icc (Xr-W) (Xr+W) → ∀ t ∈ Icc a (S x), Covered (event t x))
    (hCore : ∀ x, x 0 ∈ Icc (Xl-W) (Xr+W) →
      let z := event (S x) x
      let Y := (q x).Φ ∘ restartRayAt z
      (∀ α ∈ Icc l r, (q x).Valid (restartRayAt z α) ∧
        (q x).J (restartRayAt z α) ≤ M ∧
        (q x).e.ℓ ((q x).U (restartRayAt z α)) = α+c ∧
        Covered ((q x).graph (restartRayAt z α))) ∧
      Y l ≤ Xl+W ∧ Xr-W ≤ Y r ∧
      (x 0 ∈ Icc (Y l) (Y r) → R x = S x)) :
    ∀ x, x 0 ∈ Icc (Xl-W) (Xr+W) →
      Covered (event (R x) x) ∧
      (x 0 ∈ Icc (Xl-W) (Xl+W) ∨ x 0 ∈ Icc (Xr-W) (Xr+W) ∨
        ∃ α ∈ Icc l r,
          (q x).graph (restartRayAt (event (S x) x) α) = event (R x) x) := by
  intro x hx
  let z := event (S x) x
  let Y := (q x).Φ ∘ restartRayAt z
  obtain ⟨hs,hYl,hYr,hRS⟩ := hCore x hx
  have h₀ : R x ∈ Icc a (S x) := hR x
  by_cases hLx : x 0 < Y l
  · have h : x 0 ∈ Icc (Xl-W) (Xl+W) := ⟨hx.1,hLx.le.trans hYl⟩
    exact ⟨hL x h (R x) h₀,Or.inl h⟩
  by_cases hRx : Y r < x 0
  · have h : x 0 ∈ Icc (Xr-W) (Xr+W) := ⟨hYr.trans hRx.le,hx.2⟩
    exact ⟨hU x h (R x) h₀,Or.inr (Or.inl h)⟩
  have hmid : x 0 ∈ Icc (Y l) (Y r) := ⟨le_of_not_gt hLx,le_of_not_gt hRx⟩
  have w := pressure_window_of_chart (q x) z l r c 0 M hlr hM
    (fun α hα => (hs α hα).1) (fun α hα => (hs α hα).2.1)
    (fun α hα => (hs α hα).2.2.1)
  obtain ⟨α,hα,_,he⟩ := w.2.2.2.2 (x 0) hmid
  have hRay : restartRayAt z (x 0) = z := by
    have hz : label z = x 0 := event_label (S x) x
    rw [restartRayAt,hz,sub_self,zero_smul,add_zero]
  rw [hRay] at he
  have hEq : (q x).graph (restartRayAt z α) = event (R x) x := he.trans
    (by rw [hRS hmid])
  exact ⟨hEq ▸ (hs α hα).2.2.2,Or.inr (Or.inr ⟨α,hα,hEq⟩)⟩

/-- A fixed transverse label has a constant lapse. Position drift
there costs this lapse once, with no inverse-spacing factor beyond
the estimate for the native position speed. -/
theorem tilted_longitudinal_drift (F : Divergence.Point → ℝ) (x : Space)
    (a k s t M G : ℝ) (hst : s ≤ t) (hk : 0 ≤ k) (hkG : k ≤ G)
    (_hM : 0 ≤ M)
    (hΦ : ∀ u ∈ Icc s t, DifferentiableAt ℝ F (event (a+u*k) x) ∧
      |fderiv ℝ F (event (a+u*k) x) Divergence.dt| ≤ M) :
    |F (event (a+t*k) x)-F (event (a+s*k) x)| ≤ G*M*(t-s) := by
  let Q : ℝ → ℝ := fun u => F (event (a+u*k) x)
  have hd (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt Q (k * fderiv ℝ F (event (a+u*k) x) Divergence.dt) u := by
    have hline : HasDerivAt (fun v : ℝ => event (a+v*k) x) (k • Divergence.dt) u := by
      simpa only [event,one_mul] using
        ((((hasDerivAt_id' u).mul_const k).const_add a).smul_const Divergence.dt).add_const
          (Cartesian.spatial 2 x)
    have he := (hΦ u hu).1.hasFDerivAt.comp_hasDerivAt u hline
    simpa only [Q,map_smul,smul_eq_mul] using he
  have hB (v : ℝ) (hv : v ∈ Icc s t) : ‖deriv Q v‖ ≤ G*M := by
    rw [(hd v hv).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul hkG (hΦ v hv).2 (abs_nonneg _) (hk.trans hkG)
  have hfinal := (convex_Icc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hd v hv).differentiableAt) hB (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa only [Q,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hfinal

/-- Both ordinary collars come from one earlier open Cauchy tent.
The flat part of the restarted graph is therefore strictly inside
that tent, rather than sitting on its initial slice. -/
theorem earlier_collar_anchor {I : Set ℝ} {a b D W : ℝ}
    (ha : I ∈ 𝓝 a) (hab : a ≤ b) (hD : b-a < D) (hW : 0 < W)
    (Xl Xr : ℝ → ℝ) (hl : ContinuousAt Xl a) (hr : ContinuousAt Xr a) :
    ∃ s ∈ I, s < a ∧
      (∀ t ∈ Icc a b, t-s ∈ Ioc 0 D) ∧
      |Xl s-Xl a| < W/2 ∧ |Xr s-Xr a| < W/2 := by
  have hlb : ∀ᶠ t in 𝓝 a, |Xl t-Xl a| < W/2 :=
    (hl.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [sub_self,abs_zero] using half_pos hW)
  have hrb : ∀ᶠ t in 𝓝 a, |Xr t-Xr a| < W/2 :=
    (hr.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa only [sub_self,abs_zero] using half_pos hW)
  have hb : ∀ᶠ t in 𝓝 a, b-t < D :=
    (continuousAt_const.sub continuousAt_id).eventually_lt continuousAt_const hD
  have he : ∀ᶠ s in 𝓝[<] a,
      s ∈ I ∧ s < a ∧ b-s < D ∧ |Xl s-Xl a| < W/2 ∧ |Xr s-Xr a| < W/2 := by
    have hI : ∀ᶠ t in 𝓝 a, t ∈ I := ha
    have hlt : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
    filter_upwards [hI.filter_mono nhdsWithin_le_nhds,hlt,
      hb.filter_mono nhdsWithin_le_nhds,hlb.filter_mono nhdsWithin_le_nhds,
      hrb.filter_mono nhdsWithin_le_nhds] with s hs hi h₁ h₂ h₃
    exact ⟨hs,hi,h₁,h₂,h₃⟩
  obtain ⟨s,hs,hsa,hb,hl,hr⟩ := he.exists
  refine ⟨s,hs,hsa,fun t ht => ⟨sub_pos.mpr (hsa.trans_le ht.1),?_⟩,hl,hr⟩
  exact (sub_le_sub_right ht.2 s).trans hb.le

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.tapered_chart_band
#print axioms MHDFourCusp.MHD.GraphVector.tilted_longitudinal_drift
#print axioms MHDFourCusp.MHD.GraphVector.earlier_collar_anchor
