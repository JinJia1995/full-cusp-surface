import MHDFourCusp.RegionalSpacing
import MHDFourCusp.FixedInterval

/-!
# From fixed-interval construction to the early characteristic traces

We use the segment in the construction of MHD.FixedTime.family before
restricting it to the positive half-slab. The small negative-time margin
makes the quotient identity an equality of germs at the initial slice.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized
open PlaneRays (Background)
open PlaneFlow (Below Point)
open scoped ContDiff

theorem fixed_time {T : ℝ} (hT : 0 < T) :
    ∃ F : ℝ → PlaneRays.Profile, Regional.FixedTime F T := by
  obtain ⟨ρ,hρ,ho,hv,_⟩ := PlaneRays.rest_neighborhood
  let G := Metric.ball rest ρ
  have hG : MHD.FixedTime.Range G :=
    ⟨Metric.ball_subset_closedBall.trans ho,fun i u hu => hv i u (Metric.ball_subset_closedBall hu)⟩
  obtain ⟨r,hr,hs⟩ := MHD.FixedTime.uniform Metric.isOpen_ball (Metric.mem_ball_self hρ) hG.safe
  obtain ⟨n,hn⟩ := exists_nat_gt (T/(r/2))
  have ht := (div_lt_iff₀ (half_pos hr)).mp hn
  obtain ⟨U,h⟩ := MHD.FixedTime.iterate hG hr hs n
  have reach (s : ℝ) (hx : s ∈ Ico 0 T) : s ∈ Ioo (-r) (r+n*(r/2)) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let F := Scaled.quotient U
  have hf : ContDiff ℝ ∞ (Function.uncurry F) := Scaled.quotient_smooth h.smooth
  have hf' : ContDiff ℝ ∞ (Function.uncurry (earlyField F)) :=
    contDiff_const.add (contDiff_fst.smul hf)
  have he (ε) (z : Point) (hz : z.1 ∈ Ico 0 T) : earlyField F ε =ᶠ[𝓝 z] U ε := by
    have h₀ := reach _ hz
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds h₀.1 h₀.2)] with y hy
    exact Scaled.quotient_physical h.smooth ((h.slice _ hy).zero y.2) ε
  have hc (ε) (z : Point) (hz : z.1 ∈ Ico 0 T) : earlyField F ε z ∈ G := by
    rw [(he ε z hz).eq_of_nhds]
    exact (h.live ε z (reach _ hz)).1
  have safe (i) (ε) : Scaled.SafeSpeed (earlyField F) i T ε :=
    fun z hz => ⟨hG.safe (hc ε z hz),hG.slow i _ (hc ε z hz)⟩
  refine ⟨F,hT,?_,fun _ _ => hf.contDiffAt.of_le (by decide),
    fun i _ hz => ((safe i 0).chart hf' hz).of_le (by decide)⟩
  filter_upwards [h.initial] with ε hi
  constructor
  · refine ⟨fun x y => by rw [sub_self]; positivity,?_,?_,fun _ _ => mem_univ _,?_⟩
    · intro z hz
      exact MHD.FixedTime.transfer (h.live ε z (reach _ hz)).2 (he ε z hz)
    · intro z _
      exact Eventually.of_forall fun _ => (MHD.FixedTime.fixed_smooth hf' ε).contDiffAt
    · intro i z hz
      exact (safe i ε z hz).2
  · exact ⟨fun _ => hT,fun a => ((he ε (0,a) ⟨le_rfl,hT⟩).eq_of_nhds).trans (hi a)⟩

end MHDFourCusp.Regional
end
