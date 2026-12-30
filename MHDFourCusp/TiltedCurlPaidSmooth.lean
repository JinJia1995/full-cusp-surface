import MHDFourCusp.TiltedCurlPaidWeights
import MHDFourCusp.PressureSmoothPacked

/-!
# Regularity of the clock and native test words

One smooth chart and a smooth prescribed lapse suffice for all the
normal-curl identities. In particular differentiability of each
native word follows by composing with the explicit inverse clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem normal_curl_slope_smooth (t : Point →L[ℝ] ℝ) {g : Point → ℝ}
    {x : Point} (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0) (i : Axis) :
    ContDiffAt ℝ ∞ (entranceClockSlope t g i) x :=
  (t.contDiff.contDiffAt.mul (step_smooth hg (sideIndex i))).div hg hn

/-- All clock hits have a common bound independent of the MHD data. -/
theorem normal_curl_clock_uniform (t : Point →L[ℝ] ℝ) (g : Point → ℝ)
    (N : ℕ) {K : Set Point} (hK : IsCompact K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (hn : ∀ x ∈ K, g x ≠ 0) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ x ∈ K, normalClockSize t g N x ≤ Γ := by
  have hc : ContinuousOn (normalClockSize t g N) K := by
    unfold normalClockSize
    refine continuousOn_finset_sum (f := fun i x =>
      ∑ β ∈ Hierarchy.positive N, |jet β (entranceClockSlope t g i) x|) Finset.univ ?_
    intro i _
    refine continuousOn_finset_sum (f := fun β x => |jet β (entranceClockSlope t g i) x|)
      (Hierarchy.positive N) (fun β _ => ?_)
    intro x hx
    exact (jet_smooth (normal_curl_slope_smooth t (hg x hx) (hn x hx) i) β).continuousAt.abs.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 0 C,le_max_left _ _,fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (normalClockSize_nonneg t g N x)] at h
  exact h.trans (le_max_right _ _)

/-- Inverting the clock uses only the lapse near the image point.
No derivative of an inverse spacing enters the argument. -/
theorem normal_curl_regular (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (ht : t dt = 1)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hq : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    (∀ᶠ z in 𝓝 x, q.Valid (F z)) ∧
    ContDiffAt ℝ ∞ (state q ∘ F) x ∧
    ∀ α : Word, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (F x) := by
  intro F
  have hF : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have hz := hq.packed.comp x hF
  refine ⟨hF.continuousAt.tendsto.eventually hq.valid_germ,hz,?_⟩
  let T := fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀)
  have hT : T (F x) = x :=
    (PressureRows.entrance_clock_germ t dt d₀ g id x ht hi).self_of_nhds
  have hinv : DifferentiableAt ℝ (fun u => (g u)⁻¹) (F x - d₀) := by
    change DifferentiableAt ℝ _ (clockChange t dt g x + d₀ - d₀)
    rw [add_sub_cancel_right]
    exact hgi.inv (by rw [hi.self_of_nhds.2]; exact hi.self_of_nhds.1)
  have hTi : DifferentiableAt ℝ T (F x) := by
    have hc : DifferentiableAt ℝ (clockChange t dt (fun u => (g u)⁻¹)) (F x-d₀) :=
      differentiableAt_id.add ((t.differentiableAt.mul (hinv.sub_const 1)).smul
        (differentiableAt_const dt))
    exact hc.comp (F x) (differentiableAt_id.sub_const d₀)
  intro α
  have hjet : DifferentiableAt ℝ (jet α (state q ∘ F)) (T (F x)) := by
    rw [hT]
    exact (jet_smooth hz α).differentiableAt (by simp)
  exact hjet.comp (F x) hTi

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
