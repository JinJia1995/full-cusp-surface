import MHDFourCusp.GeneralPrefix
import MHDFourCusp.GeneralGraphTail
import MHDFourCusp.RestartGlue

/-!
# Agreement on the overlap and persistence of the correct exterior state
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
variable {K J : Set State} {δ b l u t' : ℝ} {Y : Field}

theorem Stage.onBand (h : Stage β R θ g V) (hr : Roof ε G R)
    (hs : s ∈ Icc 0 θ) (hl : ∀ y, l ≤ R y) (hd : δ ≤ (θ-s)*l)
    (safe : GraphStep.Safe K) (hk : ∀ z, Closed R θ z → V z ∈ K) :
    GraphStep.OnBand (fun y => s*R y) δ GraphStep.domain V := by
  have hc := fun {z} (hz : z ∈ GraphStep.band (fun y => s*R y) δ) =>
    hr.band_inside hs hl hd hz
  exact ⟨h.smooth,h.periodic,fun z hz => GraphStep.pair_mem safe (hk z (hc hz))
    (GraphStep.scaled_slope hr.smooth_all hr.slope ⟨hs.1,hs.2.trans h.time.2⟩ _),
    fun z hz => (h.solves z (hc hz)).self_of_nhds⟩

theorem Stage.extend (hβ : β ∈ fields) (v : Stage β R θ g V) (hr : Roof ε G R) (hs : s ∈ Icc 0 θ)
    (ht : t' ∈ Icc (0:ℝ) 1) (hd : 0 < δ) (hδ : ∀ y, s*R y + δ ≤ θ*R y)
    (hn : ∀ y, (t'-s)*R y < r)
    (w : GraphStep.Solution J r (fun y => s*R y) (restrictGraph R s V) W)
    (hy : ContDiff ℝ ∞ Y) (hp : CartesianEnergy.periodic Y)
    (left : ∀ z, clock z ≤ s*R (axis z)+δ → Y z = V z)
    (right : ∀ z, s*R (axis z) ≤ clock z → Y z = W z) :
    Stage β R t' g Y := by
  have hl (z : Point) (hz : clock z < s*R (axis z)+δ) : Y =ᶠ[𝓝 z] V :=
    ((isOpen_lt clock.continuous
      ((continuous_const.mul (hr.smooth_all.continuous.comp axis.continuous)).add
        continuous_const)).eventually_mem hz).mono fun y hy => left y (le_of_lt hy)
  have ht' (z : Point) (hz : s*R (axis z) < clock z) : Y =ᶠ[𝓝 z] W :=
    ((isOpen_lt (continuous_const.mul (hr.smooth_all.continuous.comp axis.continuous))
      clock.continuous).eventually_mem hz).mono fun y hy => right y (le_of_lt hy)
  have hh (z) (hz : Closed R t' z) (h : ¬clock z < s*R (axis z)+δ) :
      |clock z - s*R (axis z)| < r := by
    rw [abs_of_nonneg (by linarith only [hd,h])]
    linarith only [hn (axis z),hz.2]
  refine ⟨ht,hy,hp,?_,?_,?_⟩
  · intro z
    refine (left _ ?_).trans (v.initial z)
    rw [clock_event]
    exact add_nonneg (mul_nonneg hs.1 (hr.positive _)) hd.le
  · intro z hz
    by_cases he : clock z < s*R (axis z)+δ
    · exact transfer_solves (hl _ he) (v.solves z ⟨hz.1,he.le.trans (hδ _)⟩)
    refine transfer_solves (ht' _ (by linarith only [he,hd])) ?_
    have ho : Continuous fun y => |clock y - s*R (axis y)| :=
      (clock.continuous.sub (continuous_const.mul (hr.smooth_all.continuous.comp axis.continuous))).abs
    exact (ho.continuousAt.eventually_lt continuousAt_const (hh z hz he)).mono
      (fun y hy => w.equation _ hy)
  · obtain ⟨A,hA⟩ := v.tail
    obtain ⟨B,hB⟩ := hr.flat_deriv
    have hf : ∃ L, ∀ x, L ≤ |x| → deriv (fun y => s*R y) x = 0 := by
      refine ⟨B,fun x hx => ?_⟩
      rw [GraphStep.HeightSix.deriv_eq hr.smooth_all,hB x hx,mul_zero]
    obtain ⟨M,hM⟩ := GraphStep.Centered.tail (background_mem hβ) w (contDiff_const.mul hr.smooth_all) hf
      ⟨A+1,fun x hx => hA _ (hr.toRegion.closed hs x)
        (by rw [axis_push,axis_event]; exact (lt_add_one A).trans_le hx)⟩
    refine ⟨max A M,?_⟩
    intro z hz hx
    by_cases he : clock z < s*R (axis z)+δ
    · exact (left _ he.le).trans (hA _ ⟨hz.1,he.le.trans (hδ _)⟩ (max_lt_iff.mp hx).1)
    exact (right _ (by linarith only [he,hd])).trans (hM z (hh z hz he) (max_lt_iff.mp hx).2)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Stage.onBand
#print axioms MHDFourCusp.MHD.General.Comparison.Stage.extend
