import MHDFourCusp.GeneralRegional
import MHDFourCusp.GeneralTail
import MHDFourCusp.UnrestrictedSpacing

/-!
# Uniform state improvement without an assumed state range

Estimate on a compact set first. At a possible first exit, restrict
the same solution by the backward cone and a thin layer over the
initial line. The estimate on the cut graph passes to the tip by
continuity. The thickness may depend on the solution. All quantitative
bounds and the amplitude threshold were chosen before that solution.
-/

set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Below Slope)
open PlaneRays (Background Entrance)
open PlaneEquations (SolutionAt)
open Regional (truncate truncate_slope truncate_past truncate_tip)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D r L : ℝ} {K : Set State}

theorem smaller_ball (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (hk : IsCompact K) (hz : K ⊆ zone) (hr : 0 < r) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Background T U (b p) K →
      (∀ x, 0 < T x) → (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → z.1 ≤ L/ε → ‖U z - background (b p)‖ ≤ r/2 := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  let A := 18*(D+1)
  let τ := 4*A+1
  have hA : 0 < A := by unfold A; positivity
  have e : Entrance K τ A (1/2) :=
    ⟨zone_gap hz,hA,by norm_num,by unfold τ; linarith⟩
  have ha : D * Entry.radius (1/2) 3 < A := by
    norm_num [A,Entry.radius]
    linarith only [hd]
  obtain ⟨M,C,_,_,hw⟩ := windows hb hc h hf hs 0 hk ho e.time_pos
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hk ho
  obtain ⟨B,_,hb'⟩ := regional_mixed hb hc h hf hd hs 0 (n := 3) (by decide) hk hz e ha hl
  have small (Q : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Q * ε < r/2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using half_pos hr))
  filter_upwards [hw,hb',small (StrongEstimate.total G*(2*M)*τ + M),small B]
    with ε he hlong h₁ h₂ p T U bg hp h₀ z hbelow ht
  rcases le_total z.1 τ with early|late
  · exact ((he p T U bg hp h₀).state hG hbelow early).trans h₁.le
  · exact (hlong p T U bg hp h₀ z hbelow late
      ((sub_le_self _ e.time_pos.le).trans ht)).1.trans h₂.le

theorem tube_control (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (hk : IsCompact K) (hz : K ⊆ zone) (hr : 0 < r)
    (hK : ∀ u ∈ fields, Metric.closedBall (background u) r ⊆ K) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Slope T → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      (∀ z, Below T z → SolutionAt (b p) U z) →
      (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) →
      ∀ z, Below T z → z.1 ≤ L/ε → U z ∈ Metric.ball (background (b p)) r := by
  obtain ⟨M,hM⟩ := ((profile_jets h hf).bound hs 0).exists
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε * M < r :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [smaller_ball hb hc h hf hd hs hk hz hr hl,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds small] with ε he hε hsmall
  intro p T U ht hp h₀ hu hu' z hbelow htime
  have hi (x : ℝ) : ‖data (b p) (φ p) ε x - background (b p)‖ < r := by
    rw [data,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    have hv := hM 0 le_rfl p x
    rw [iteratedDeriv_zero] at hv
    exact (mul_le_mul_of_nonneg_left hv (le_of_lt hε)).trans_lt hsmall
  obtain ⟨q,hq,hthin⟩ := thin_layer (hb p) (hs p) ht hp h₀ hu hr hi
  rw [Metric.mem_ball,dist_eq_norm]
  apply Bootstrap.cone_induction le_rfl hbelow.1 (fun y => ‖U y - background (b p)‖ < r)
  · intro y hy hh
    have hdiff := (hu _ (hbelow.cone_subset ht hy.1)).diff
    exact (hdiff.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const hh
  · intro y hy past
    have hy' : Below T y := hbelow.cone_subset ht hy.1
    rcases lt_or_ge y.1 q with hlo|hhi
    · exact hthin _ hy' hlo
    have hstate : ∀ w, Below (truncate T y q) w → U w ∈ K := by
      intro w hw
      apply hK _ (hb p)
      rw [Metric.mem_closedBall,dist_eq_norm]
      obtain ⟨hw',hstep⟩ := truncate_past hw
      rcases hstep with hlt|⟨hpast,hbefore⟩
      · exact (hthin w hw' hlt).le
      · exact (past w hpast hbefore).le
    have bg : Background (truncate T y q) U (b p) K :=
      ⟨truncate_slope ht _ _,fun w hw => hu w (truncate_past hw).1,
        fun w hw => hu' w (truncate_past hw).1,hstate,
        fun i w hw => zone_speed i (hz (hstate w hw))⟩
    have hh := he p _ U bg
      (fun x => lt_min (hp x) (hq.trans_le (le_max_left _ _))) h₀
    have hcont := ((hu _ hy').diff.continuousAt.sub
      (continuousAt_const (y := background (b p)))).norm
    exact (truncate_tip (q := q) hy' (hq.trans_le hhi) hcont
      (fun w hw hw' => hh w hw (hw'.le.trans (hy.1.1.2.trans htime)))).trans_lt (half_lt_self hr)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.tube_control
