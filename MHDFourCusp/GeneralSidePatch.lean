import MHDFourCusp.GeneralSideDrift

/-!
# Periodic physical cylinders with uniform pointwise range control
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

open General (background fields)
open General.Slab (reference_offset reference_zone unit_word)
open Divergence (Field SolvesAt dt)
open Fiber.CollarInverse (FootData imagePoint footPrice normalized_footprint footprint_margin
  scaled_positive)
variable {b r ρ Δ c σ : ℝ} {L : ℕ} {g : Space → State} {z₀ : Space}
open Terminal.EntranceCell (exterior_local_from_germs)

private theorem spatial_bound {x : Strip.Point 2} {p : Point} {r : ℝ}
    (h : ‖spaceProj 2 p-x‖ < r) : |Cartesian.longitudinal 2 p-x 0| < r := by
  have h₀ := (norm_le_pi_norm (spaceProj 2 p-x) 0).trans_lt h
  rw [Real.norm_eq_abs] at h₀
  exact h₀

private theorem dilate_time {t s r : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < r*(L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < r := by
  rw [abs_mul,abs_of_pos hL,mul_comm,← lt_div_iff₀ hL,div_eq_mul_inv]
  exact h

private theorem dilate_long {t s : ℝ} (hL : 0 < (L:ℝ))
    (h : |t-s| < (L:ℝ)⁻¹) : |(L:ℝ)*(t-s)| < 1 :=
  dilate_time hL (by rwa [one_mul])

theorem patch_near (hm : 1 ≤ m) (hr : 0 < r) :
    ∃ ρ > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ b ∈ fields, ∀ (L : ℕ) (s : ℝ) (x : Space)
      (f : Space → State) (ε : ℝ), 0 < ε → 0 < (L:ℝ) → ε^8/2 ≤ (L:ℝ)⁻¹ →
      Slice (fun y => f (x+(L:ℝ)⁻¹ • y)) m b r →
      ∃ v : Field, LocalPatch v f s x (L:ℝ)⁻¹ (ρ*(L:ℝ)⁻¹) ε (1/2) A m ∧
        ∀ p, |time 2 p-s| < ρ*(L:ℝ)⁻¹ → |Cartesian.longitudinal 2 p-x 0| < (L:ℝ)⁻¹ →
          v p ∈ Metric.ball (background b) r := by
  obtain ⟨H,hH,folded⟩ := folded_budget (by norm_num : (0:ℝ) ≤ 1) (m+6)
  obtain ⟨a,_,ha,τ,hτ,C,hC,solve⟩ := exterior_local_from_germs
    (by norm_num : (0:ℝ) ≤ 1) hH zero_lt_one (by norm_num) reference_zone m
  have he : (1/8:ℝ) ∈ Ioc 0 a := by rw [ha]; norm_num
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, C*t < r/2 :=
    ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,hρ,cheap⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 τ from Ioo_mem_nhdsGT hτ).and small).exists
  refine ⟨ρ,hρ.1,decodeCost C m,decodeCost_nonneg hC _,?_⟩
  intro b hb L s x f ε hε hL hs good
  have unit : (1/8:ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨sm,words,per,range⟩ := folded (1/8) L x f unit (good.ready hb)
  obtain ⟨v,hv,hper,trace,live⟩ := solve (foldedData f x L) (1/8) 0 0 he
    (fun _ _ => sm.contDiffAt) (fun z _ => words z)
    (fun z _ => per 1 z) (fun z _ => per 2 z) (fun z _ => range z)
  let T := blow (atLabel s x) L
  have sub : CollarScaled.rectangle 0 0 ρ 1 ⊆ CollarScaled.rectangle 0 0 τ 1 :=
    fun _ hz => ⟨hz.1.trans hρ.2,hz.2⟩
  have rect (p : Point) (ht : |time 2 p-s| < ρ*(L:ℝ)⁻¹)
      (hp : |Cartesian.longitudinal 2 p-x 0| < (L:ℝ)⁻¹) : T p ∈ CollarScaled.rectangle 0 0 ρ 1 := by
    change |time 2 (blow (atLabel s x) L p)-0| < ρ ∧
      |Cartesian.longitudinal 2 (blow (atLabel s x) L p)-0| < 1
    rw [sub_zero,sub_zero,blown_time,blown_long]
    exact ⟨dilate_time hL ht,dilate_long hL hp⟩
  refine ⟨v ∘ T,⟨hv.comp (blow_smooth _ _),fun j => blow_shift _ _ (hper j),?_,?_⟩,?_⟩
  · intro p ht hp
    have hl := spatial_bound (hp.trans (half_lt_self (inv_pos.mpr hL)))
    refine (trace (T p) ?_ ?_).trans (central_trace hL f s hp)
    · rw [blown_time,ht,sub_self,mul_zero]
    · rw [sub_zero,blown_long]
      exact dilate_long hL hl
  · intro p ht hp
    obtain ⟨safe,sol,bd⟩ := live (T p) (sub (rect p ht hp))
    exact ⟨safe,blow_solves (hv.differentiable (by simp) (T p)) sol,
      fun α hα => blow_estimate_scaled unit hε hL hs hv hC α hα (bd α hα)⟩
  · intro p ht hp
    exact good.folded_near hv hm hC cheap trace (fun z hz => (live z (sub hz)).2.2) (rect p ht hp)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.patch_near
