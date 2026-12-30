import MHDFourCusp.LabelEntry
import MHDFourCusp.RegularMixed
import MHDFourCusp.PhysicalEndpoint

/-!
# The spacing expansion through two label derivatives on a regular solution

We choose an auxiliary early solution with two additional derivatives on
the entrance slice. The task then reduces to the uniform estimates on
a regular graph and equality of the early germs. The statement for the
physical development has no differentiability assumption in ε.
-/

set_option autoImplicit false
namespace MHDFourCusp.LabelPropagation
open Set Filter Topology MHD MHD.PlaneEquations Mixed
open MHD.Linearized
open Regional (earlyField)
open PlaneRays (Background Entrance X α)
open PlaneFlow (Below)
open Interaction (graph spacing)
open scoped ContDiff
noncomputable section

variable {K : Set State} {F : ℝ → Field} {i : Family} {U : Field} {x : Scalar}
variable {ε a τ A δ L C D T₀ : ℝ}

/-- Keep the higher regularity already supplied by the fixed-time
construction. The negative-time margin allows equality of germs even
on the initial section. -/
theorem smooth_entry (ht : 0 < τ) :
    ∃ F : ℝ → Field, Regional.FixedTime F (τ+1) ∧ Regular F τ := by
  obtain ⟨ρ,hρ,ho,hv,_⟩ := PlaneRays.rest_neighborhood
  let G := Metric.ball rest ρ
  have hG : MHD.FixedTime.Range G :=
    ⟨Metric.ball_subset_closedBall.trans ho,fun i u hu => hv i u (Metric.ball_subset_closedBall hu)⟩
  obtain ⟨r,hr,hs⟩ := MHD.FixedTime.uniform Metric.isOpen_ball (Metric.mem_ball_self hρ) hG.safe
  obtain ⟨n,hn⟩ := exists_nat_gt ((τ+1)/(r/2))
  have hl := (div_lt_iff₀ (half_pos hr)).mp hn
  obtain ⟨U,h⟩ := MHD.FixedTime.iterate hG hr hs n
  have reach (s : ℝ) (hx : s ∈ Ico 0 (τ+1)) : s ∈ Ioo (-r) (r+n*(r/2)) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let F := Scaled.quotient U
  have hf : ContDiff ℝ ∞ (Function.uncurry F) := Scaled.quotient_smooth h.smooth
  have hf' : ContDiff ℝ ∞ (Function.uncurry (earlyField F)) :=
    contDiff_const.add (contDiff_fst.smul hf)
  have he (ε) (z : Point) (hz : z.1 ∈ Ico 0 (τ+1)) : earlyField F ε =ᶠ[𝓝 z] U ε := by
    have h₀ := reach _ hz
    filter_upwards [continuousAt_fst.tendsto.eventually (Ioo_mem_nhds h₀.1 h₀.2)] with y hy
    exact Scaled.quotient_physical h.smooth ((h.slice _ hy).zero y.2) ε
  have hc (ε) (z : Point) (hz : z.1 ∈ Ico 0 (τ+1)) : earlyField F ε z ∈ G := by
    rw [(he ε z hz).eq_of_nhds]
    exact (h.live ε z (reach _ hz)).1
  have safe (i) (ε) : Scaled.SafeSpeed (earlyField F) i (τ+1) ε :=
    fun z hz => ⟨hG.safe (hc ε z hz),hG.slow i _ (hc ε z hz)⟩
  refine ⟨F,⟨by positivity,?_,fun _ _ => hf.contDiffAt.of_le (by decide),
    fun i _ hz => ((safe i 0).chart hf' hz).of_le (by decide)⟩,
    fun _ => hf.contDiffAt.of_le (by decide),fun i a =>
      ((safe i 0).chart hf' (q := (τ,a)) ⟨ht.le,lt_add_one _⟩).of_le (by decide)⟩
  filter_upwards [h.initial] with ε hi
  constructor
  · refine ⟨fun x y => by rw [sub_self]; positivity,?_,?_,fun _ _ => mem_univ _,?_⟩
    · intro z hz
      exact MHD.FixedTime.transfer (h.live ε z (reach _ hz)).2 (he ε z hz)
    · intro z _
      exact Eventually.of_forall fun _ => (MHD.FixedTime.fixed_smooth hf' ε).contDiffAt
    · intro i z hz
      exact (safe i ε z hz).2
  · exact ⟨fun _ => by positivity,fun a => ((he ε (0,a) ⟨le_rfl,by positivity⟩).eq_of_nhds).trans (hi a)⟩

/-- All the expansion inputs to `PlaneEndpoint.Regular` at a point,
using ordinary derivatives on the horizontal slice. -/
structure Values (i : Family) (U : Field) (x : Scalar) (q : Point) (ε D : ℝ) : Prop where
  expansion : LongTime.Expansion i U x q.2 q.1 ε D
  jet : Jet i U x q.2 q.1 ε D
  first : (timingData i).First D ε q.1 q.2 (deriv (PlaneEndpoint.J x q.1) q.2)
  second : (timingData i).Second D ε q.1 q.2 (deriv (deriv (PlaneEndpoint.J x q.1)) q.2)
  rate : (timingData i).TimeRate D ε q.2 (fderiv ℝ (spacing x) q (1,0))
  wave : |amplitude i U x q - ε * deriv (projected i) q.2| ≤ D*ε^2

theorem values {q : Point} (h : LongTime.Expansion i U x q.2 q.1 ε C)
    (hj : Jet i U x q.2 q.1 ε D) (hs : ContDiffAt ℝ ∞ x q)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hc : 0 ≤ C) (hd : 0 ≤ D) {M : ℝ}
    (hm : 0 ≤ M) (hv : |V₂ i q.2| ≤ M) : Values i U x q ε (C+D+M) := by
  have e := h.mono he (show C ≤ C+D+M by linarith)
  have j := hj.mono he (show D ≤ C+D+M by linarith)
  have h₁ : ContDiffAt ℝ 2 (spacing x) (q.1,q.2) := direction_regular hs _ (by decide)
  refine ⟨e,j,?_,?_,e.rate,?_⟩
  · change (timingData i).First _ _ _ _ (dk 1 (fun a => spacing x (q.1,a)) q.2)
    rw [row_label h₁ (by decide) (by decide)]
    exact j.first
  · change (timingData i).Second _ _ _ _ (dk 2 (fun a => spacing x (q.1,a)) q.2)
    rw [row_label h₁ (by decide) (by decide)]
    exact j.second
  · refine (abs_sub_le _ _ _).trans ((add_le_add_right h.wave _).trans ?_)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ C*ε^2 + ε^2 * M := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he he' (by decide)) hc)
        (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
      _ = (C+M)*ε^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The constant is uniform in the four families and all regular
solutions with horizon at most L/ε. No auxiliary solution occurs in
the assumptions. -/
theorem on_regular (hl : 0 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (ha : Entry.radius δ 3 < A) (ht : 2*A < δ*τ) (hsep : A+9 ≤ τ) :
    ∃ D > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regional.Regular T U ε →
      (∀ x, T x ≤ L/ε) → ∀ z, Below T z → τ ≤ z.1 →
        ∀ i, |α U i z| ≤ A → ∀ y ∈ Icc τ z.1, Values i U (X U i) (y,α U i z) ε D := by
  obtain ⟨K,hK,ho,e,C,hC,hu⟩ := Regional.estimates 3 (p := 3) (by decide) hl hd hd' ha ht
  obtain ⟨F,hF,hr⟩ := smooth_entry e.time_pos
  obtain ⟨D,hD,hj⟩ := all_rays hF hr hK ho e ha hl hsep (lt_add_one _)
  obtain ⟨R,B,hB,hb⟩ := Regional.regional hK ho e ha hl
  have hs (a : ℝ) (hay : a ∈ Icc (-A) A) : |a|+9 ≤ τ :=
    (add_le_add_right (abs_le.mpr hay) 9).trans hsep
  obtain ⟨E,hE,he⟩ := LongTime.uniform hF.slab isCompact_Icc
    ⟨e.time_pos.le,lt_add_one _⟩ hs hK ho hB L
  choose m hm using fun i =>
    (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
      (V₂_smooth i).continuous.continuousOn
  let M := ∑ i, |m i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨E+D+M,by positivity,?_⟩
  filter_upwards [hu,hj,hb,he,eventually_nhdsWithin_of_eventually_nhds hF.solution]
    with ε hu' hj' hb' he' f T U h hT z hz hτ i hi y hy
  have reg := hu' T U h hT
  have bg := reg.bg
  have ht' := (sub_le_self z.1 e.time_pos.le).trans (hz.2.le.trans (hT _))
  have ray := (hb' T U bg h.datum).principal bg e.time_pos.le reg.pos reg.small hz hτ ht' hi
  obtain ⟨hu₀,hx⟩ := Regional.common_entry f.1 f.2 bg h.datum hz e.time_pos (lt_add_one _) hτ i
  have hcoeff := he' i U (X U i) _ _ (abs_le.mp hi) ray hu₀ hx y hy
  have jet := hj' T U bg h.datum z hz hτ ht' i hi y hy
  refine values hcoeff jet (ray.smoothX _ hy) reg.pos.le reg.small hE.le hD.le hM ?_
  have hh := (hm i _ (abs_le.mp hi)).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (Finset.single_le_sum (f := fun j => |m j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end
end MHDFourCusp.LabelPropagation
