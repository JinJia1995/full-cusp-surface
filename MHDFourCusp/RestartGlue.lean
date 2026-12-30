import MHDFourCusp.RestartBound
import MHDFourCusp.TiltedExtension
import MHDFourCusp.TiltedTail

/-!
# Extending across a restart graph

The overlap is on the future side of the restarting graph. Its
width can shrink. Only the lifetime of the new solution has to be
uniform. This distinction avoids any backward uniqueness hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

variable {K J : Set State} {δ b l u t' : ℝ} {Y : Field}

theorem Roof.bounds (hr : Roof ε T R) :
    ∃ l u, 0 < l ∧ 0 < u ∧ ∀ y, l ≤ R y ∧ R y ≤ u := by
  obtain ⟨A,hA⟩ := hr.flat_deriv
  have ht := compact_height_range hr.smooth_all hA
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := ht.exists_isMinOn (range_nonempty R) continuousOn_id
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := ht.exists_isMaxOn (range_nonempty R) continuousOn_id
  exact ⟨_,_,hr.strictly y,hr.strictly x,fun z => ⟨hy (mem_range_self z),hx (mem_range_self z)⟩⟩

theorem transfer_solves {z : Point} (he : Y =ᶠ[𝓝 z] V)
    (hv : ∀ᶠ p in 𝓝 z, SolvesAt V p) : ∀ᶠ p in 𝓝 z, SolvesAt Y p := by
  filter_upwards [he.eventuallyEq_nhds,hv] with y hy h
  have hx : Divergence.spatial Y y = Divergence.spatial V y := by
    funext i
    rw [Divergence.spatial,Divergence.spatial,hy.fderiv_eq (𝕜 := ℝ)]
  rw [SolvesAt,hx,hy.eq_of_nhds,hy.fderiv_eq (𝕜 := ℝ)]
  exact h

theorem Roof.band_inside (hr : Roof ε T R) (hs : s ∈ Icc 0 θ) (hl : ∀ y, l ≤ R y)
    (hd : δ ≤ (θ-s)*l) {z} (hz : z ∈ GraphStep.band (fun y => s*R y) δ) :
    Closed R θ z := by
  have h₁ := mul_nonneg hs.1 (hr.positive (axis z))
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left (hl (axis z)) (sub_nonneg.mpr hs.2))
  change clock z - s*R (axis z) ∈ Icc 0 δ at hz
  constructor <;> linarith only [h₁,h₂,hz.1,hz.2]

theorem Prefix.onBand (h : Prefix R θ g V) (hr : Roof ε T R)
    (hs : s ∈ Icc 0 θ) (hl : ∀ y, l ≤ R y) (hd : δ ≤ (θ-s)*l)
    (safe : GraphStep.Safe K) (hk : ∀ z, Closed R θ z → V z ∈ K) :
    GraphStep.OnBand (fun y => s*R y) δ GraphStep.domain V := by
  have hc := fun {z} (hz : z ∈ GraphStep.band (fun y => s*R y) δ) =>
    hr.band_inside hs hl hd hz
  exact ⟨h.smooth,h.periodic,fun z hz => GraphStep.pair_mem safe (hk z (hc hz))
    (GraphStep.scaled_slope hr.smooth_all hr.slope ⟨hs.1,hs.2.trans h.time.2⟩ _),
    fun z hz => (h.solves z (hc hz)).self_of_nhds⟩

theorem Prefix.extend (v : Prefix R θ g V) (hr : Roof ε T R) (hs : s ∈ Icc 0 θ)
    (ht : t' ∈ Icc (0:ℝ) 1) (hd : 0 < δ) (hδ : ∀ y, s*R y + δ ≤ θ*R y)
    (hn : ∀ y, (t'-s)*R y < r)
    (w : GraphStep.Solution J r (fun y => s*R y) (restrictGraph R s V) W)
    (hy : ContDiff ℝ ∞ Y) (hp : CartesianEnergy.periodic Y)
    (left : ∀ z, clock z ≤ s*R (axis z)+δ → Y z = V z)
    (right : ∀ z, s*R (axis z) ≤ clock z → Y z = W z) :
    Prefix R t' g Y := by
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
    obtain ⟨M,hM⟩ := w.tail (contDiff_const.mul hr.smooth_all) hf
      ⟨A+1,fun x hx => hA _ (hr.toRegion.closed hs x)
        (by rw [axis_push,axis_event]; exact (lt_add_one A).trans_le hx)⟩
    refine ⟨max A M,?_⟩
    intro z hz hx
    by_cases he : clock z < s*R (axis z)+δ
    · exact (left _ he.le).trans (hA _ ⟨hz.1,he.le.trans (hδ _)⟩ (max_lt_iff.mp hx).1)
    exact (right _ (by linarith only [he,hd])).trans (hM z (hh z hz he) (max_lt_iff.mp hx).2)

end MHDFourCusp.MHD.CartesianEnergy
end
