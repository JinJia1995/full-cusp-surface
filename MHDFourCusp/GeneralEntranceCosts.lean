import MHDFourCusp.GeneralEntranceStrip

/-!
# Compact control of the pressure scale, compression and curvature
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
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {c : PlaneBounds} {D A s L : ℝ}

structure Calibrated (J : ℝ) (i : Family) (b : ℝ) (d : Localization.Profile) : Prop where
  one : 1 < J
  scale : |pivot i b d| ≤ J
  reciprocal : |(pivot i b d)⁻¹| ≤ J
  length : ratio i d ≤ J
  inverse : (ratio i d)⁻¹ ≤ J
  width : |gauge i b| ≤ J
  cost : |(gauge i b)⁻¹| ≤ J
  compression : d.k ≤ J
  duration : d.k⁻¹ ≤ J
  curve : d.curvature ≤ J
  bend : d.curvature⁻¹ ≤ J

theorem common_calibration (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) :
    ∀ᶠ J : ℝ in atTop, ∀ i p, Calibrated J i (b p) (timingData (hb p) (hm p) i) := by
  apply eventually_all.mpr
  intro i
  let d := fun p => timingData (hb p) (hm p) i
  have td := timing_continuous hb hc hs hm hf i
  have hk : Continuous (fun p => (d p).k) := td.2.2.2.2
  have hκ : Continuous (fun p => (d p).curvature) :=
    Endpoint.curvature_cont (d := d) (timing_jets hb hc hs hm hf i).1
      (label_continuous hb hc hs hm hf i) td.1
  have hg : Continuous (fun p => gauge i (b p)) :=
    continuous_const.div (genuine_continuous hb hc i) (fun p => genuine_ne i (background_oblique (hb p)))
  have hr : Continuous (fun p => ratio i (d p)) := hk.div_const _
  have hp : Continuous (fun p => pivot i (b p) (d p)) := by
    simp_rw [pivot_eq]
    exact hg.mul hr
  filter_upwards [eventually_gt_atTop (1:ℝ),Endpoint.eventually_bound hp.abs,
    Endpoint.eventually_bound (hp.inv₀ (fun p => pivot_ne (hb p) _ _)).abs,
    Endpoint.eventually_bound hr,Endpoint.eventually_bound (hr.inv₀ (fun p => (ratio_pos i (d p)).ne')),
    Endpoint.eventually_bound hg.abs,Endpoint.eventually_bound (hg.inv₀ (fun p => gauge_ne i (hb p))).abs,
    Endpoint.eventually_bound hk,Endpoint.eventually_bound (hk.inv₀ (fun p => (d p).k_pos.ne')),
    Endpoint.eventually_bound hκ,Endpoint.eventually_bound (hκ.inv₀ (fun p => (d p).curvature_pos.ne'))]
    with J hJ scale reciprocal len inv width cost compression duration curve bend p
  exact ⟨hJ,scale p,reciprocal p,len p,inv p,width p,cost p,compression p,duration p,curve p,bend p⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.common_calibration
