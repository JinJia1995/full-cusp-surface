import MHDFourCusp.PressureWork

/-!
# The minimum spacing on a pressure strip

The transverse directions are periodic. Taking the minimum on a closed
fundamental cell therefore suffices. We need neither a distinguished
minimizer nor a continuous choice of one. To use the minimum theorem
on a closed time interval, extend the spacing slightly to the left and
freeze both coefficients outside the enlarged interval.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology Set
open PressureRows (Chart)
open PressureEnergy (event vec Box Space)
open scoped ContDiff

namespace Top

abbrev Cell (b : Box) := ↥(Icc b.lo b.hi)

def level (b : Box) (q : Chart) (t : ℝ) (z : Cell b) := q.J (event t z)

def μ (b : Box) (q : Chart) (t : ℝ) := sInf (range (level b q t))

end Top
open Top
variable {q : Chart} {b : Box} {cut : ℝ → ℝ}

namespace Strip
variable (h : Strip b q cut)
include h

theorem minimum {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    IsLeast (range (level b q t)) (μ b q t) := by
  letI : Nonempty (Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
  have hc : Continuous (level b q t) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hj : ContinuousAt q.J (event t z) := (h.smooth t ht z z.property).frame.J.continuousAt
    exact hj.comp (f := fun z : Cell b => event t z)
      (PressureEnergy.Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
  exact (isCompact_range hc).isLeast_sInf (range_nonempty _)

theorem lower {t : ℝ} (ht : t ∈ Icc b.start b.stop) {z : Space} (hz : z ∈ Icc b.lo b.hi) :
    μ b q t ≤ q.J (event t z) := (h.minimum ht).2 ⟨⟨z,hz⟩,rfl⟩

theorem left_extension :
    ∃ a < b.start, ∀ t ∈ Icc a b.stop, ∀ z ∈ Icc b.lo b.hi,
      ContDiffAt ℝ 1 q.J (event t z) := by
  have H : ∀ᶠ t in 𝓝 b.start, ∀ z ∈ Icc b.lo b.hi, ContDiffAt ℝ 1 q.J (event t z) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz
    have hj : ContDiffAt ℝ 1 q.J (event b.start z) :=
      (h.smooth _ (left_mem_Icc.mpr b.time) _ hz).frame.J
    exact (PressureEnergy.Box.event_cont.tendsto _).eventually (hj.eventually (by simp))
  obtain ⟨δ,hδ,hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  refine ⟨b.start - δ,sub_lt_self _ hδ,?_⟩
  intro t ht z hz
  by_cases he : b.start ≤ t
  · exact (h.smooth t ⟨he,ht.2⟩ z hz).frame.J
  · apply hg _ z hz
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith⟩

theorem spacing_extension :
    ∃ J D : ℝ → Cell b → ℝ, Spacing.Slab J D (μ b q) b.start b.stop ∧
      ∀ t ∈ Icc b.start b.stop, ∀ z, J t z = q.J (event t z) ∧ D t z = dJ q (event t z) .t := by
  obtain ⟨a,ha,hJ⟩ := h.left_extension
  let τ : ℝ → ℝ := fun t => max a (min t b.stop)
  have tr (t : ℝ) : τ t ∈ Icc a b.stop :=
    ⟨le_max_left _ _,max_le (ha.le.trans b.time) (min_le_right _ _)⟩
  have tt (t : ℝ) (ht : t ∈ Icc b.start b.stop) : τ t = t :=
    by simp only [τ,min_eq_left ht.2,max_eq_right (ha.le.trans ht.1)]
  let F : ℝ × Cell b → Point := fun p => event (τ p.1) p.2
  have hf : Continuous F := PressureEnergy.Box.event_cont.comp
    ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd.subtype_val)
  let J : ℝ → Cell b → ℝ := fun t z => q.J (event (τ t) z)
  let D : ℝ → Cell b → ℝ := fun t z => dJ q (event (τ t) z) .t
  have hd (p : ℝ × Cell b) : ContDiffAt ℝ 1 q.J (F p) := hJ _ (tr p.1) p.2 p.2.property
  refine ⟨J,D,⟨?_,?_,?_,?_⟩,?_⟩
  · exact continuous_iff_continuousAt.mpr fun p =>
      (hd p).continuousAt.comp (f := F) hf.continuousAt
  · exact continuous_iff_continuousAt.mpr fun p =>
      (PressureEnergy.Graph.FrameC1.partial0 .t (hd p)).continuousAt.comp
        (f := F) hf.continuousAt
  · intro t ht z
    have ht' := Ico_subset_Icc_self ht
    have hj : DifferentiableAt ℝ q.J (event t z) :=
      (hJ t ⟨ha.le.trans ht.1,ht.2.le⟩ z z.property).differentiableAt le_rfl
    have he : HasDerivAt (fun s => event s z) (vec .t) t := by
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hh := hj.hasFDerivAt.comp_hasDerivAt (f := fun s => event s z) t he
    rw [show D t z = dJ q (event t z) .t from by simp only [D,tt t ht'],
      dJ, PressureEnergy.partial_eq hj]
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (ha.trans_le ht.1) ht.2] with s hs
    exact congrArg (fun r => q.J (event r z))
      (show τ s = s by simp only [τ,min_eq_left hs.2.le,max_eq_right hs.1.le])
  · intro t ht
    rw [show J t = level b q t from by funext z; simp only [J,level,tt t ht]]
    exact h.minimum ht
  · intro t ht z
    simp only [J,D,tt t ht,and_self]

/-- The clock is the physical spatial minimum of J. The compression
bound may include ties on any closed subset of the label cell. -/
theorem clock {r : ℝ} (hr : 0 < r) (hj : b.On (fun x => q.J x ≤ 1))
    (hd : b.On (fun x => r ≤ -dJ q x .t)) : Time.Clock (μ b q) b.start b.stop r := by
  obtain ⟨J,D,hs,hg⟩ := h.spacing_extension
  refine Spacing.clock hs b.time hr ?_ ?_ ?_
  · have ht := left_mem_Icc.mpr b.time
    have hz := left_mem_Icc.mpr b.sides
    exact (h.lower ht hz).trans (hj _ ht _ hz)
  · intro t ht z
    rw [(hg t ht z).1]
    exact (h.smooth _ ht _ z.property).valid.positive
  · intro t ht z
    have ht' := Ico_subset_Icc_self ht
    rw [(hg t ht' z).2]
    exact le_neg.mpr (hd t ht' _ z.property)

end Strip
end MHDFourCusp.MHD.PressureWord
end
