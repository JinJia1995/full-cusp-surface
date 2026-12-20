import FullCuspBarrier
import FullCuspCutoffSpec
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth test with the sign of the incoming flux

The desired cutoff is positive where the averaged distance plus
a small constant is less than an exponentially shrinking radius.
The additive constant absorbs both the error in the distance and
the error in its one-sided derivative. At the edge of the prescribed
tube the defining expression is strictly negative. Continuity in
the full space therefore gives a zero germ also at the initial and
terminal slices.
-/
namespace Cusp.FullBoundary.Distance
open Set Filter Cartesian FullAtlas
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Problem n E} {d : Development P} {p : Space n} (h : Distance d p)

theorem choose_gauge (hp : 0 < time n p) {c : ℝ} (hc : 0 < c) :
    ∃ u : Gauge h, u.c = c := by
  let k := 1 + 2*h.L*time n p
  have hk : 0 < k := add_pos one_pos (mul_pos (mul_pos two_pos h.pos) hp)
  let θ := min (1/2) ((c/4)/k)
  have tiny : θ ≤ (c/4)/k := min_le_right _ _
  have pos : 0 < θ := lt_min (by norm_num) (div_pos (by positivity) hk)
  have short : θ < 1 := (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have budget : θ+2*h.L*(θ*time n p) ≤ c/4 := by
    have b := (le_div_iff₀ hk).mp tiny
    exact (show θ+2*h.L*(θ*time n p) = θ*k by unfold k;ring).le.trans b
  exact ⟨⟨θ,c,pos,short,hc,budget,hp⟩,rfl⟩

theorem past_time {q : Space n} (hp : 0 ≤ time n p)
    (hq : q ∈ past P.B d.sol p) : time n q ∈ Icc 0 (time n p) := by
  rcases hq with rfl | ⟨γ,a,ha,ht,eq,_,he,_⟩
  · exact ⟨hp,le_rfl⟩
  · rw [← eq,he]
    exact ⟨ha,ht.le⟩

theorem positive_gate {z : ℝ} (hz : 0 < z) :
    HasDerivAt expNegInvGlue (Real.exp (-z⁻¹)* - (-(z^2)⁻¹)) z := by
  apply (hasDerivAt_inv hz.ne').neg.exp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with t ht
  exact if_neg (not_le.mpr ht)

theorem gate_sign {F : Space n → ℝ} (s : ContDiff ℝ 1 F) (q v : Space n)
    (sign : 0 < F q → fderiv ℝ F q v ≤ 0) :
    fderiv ℝ (expNegInvGlue ∘ F) q v ≤ 0 := by
  rcases le_or_gt (F q) 0 with neg|pos
  · have lo : IsLocalMin (expNegInvGlue ∘ F) q := by
      filter_upwards with z
      exact (expNegInvGlue.zero_of_nonpos neg).le.trans (expNegInvGlue.nonneg (F z))
    rw [lo.fderiv_eq_zero,ContinuousLinearMap.zero_apply]
  · have derivative := (positive_gate pos).comp_hasFDerivAt q
      (s.differentiable le_rfl q).hasFDerivAt
    rw [derivative.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,neg_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sign pos)

def test (h : Distance d p) (r c : ℝ) (φ : Space n → ℝ) (q : Space n) :=
  r/2 * Real.exp (-h.L * time n q) - φ q - c

theorem test_smooth (r c : ℝ) {φ : Space n → ℝ} (s : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (h.test r c φ) :=
  ((contDiff_const.mul ((contDiff_const.mul (time n).contDiff).exp)).sub s).sub contDiff_const

theorem test_sign {q w : Space n} {r c : ℝ} {φ : Space n → ℝ} (s : ContDiff ℝ 1 φ)
    (hc : 0 < c) (unit : time n w = 1)
    (close : |φ q - h.D q| ≤ c/4)
    (lower : -(h.L * (h.D q + c/2)) ≤ fderiv ℝ φ q w)
    (pos : 0 < h.test r c φ q) : fderiv ℝ (h.test r c φ) q w ≤ 0 := by
  have der := (((((time n).hasFDerivAt (x := q)).const_mul (-h.L)).exp.const_mul (r/2)).sub
    (s.differentiable le_rfl q).hasFDerivAt).sub_const c
  unfold test at pos ⊢
  rw [der.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,unit]
  have grow : h.D q + c/2 ≤ r/2 * Real.exp (-h.L*time n q) :=
    by linarith only [pos,(abs_le.mp close).1,hc]
  linarith only [lower,mul_le_mul_of_nonneg_left grow h.pos.le]

theorem weighted {r c : ℝ} (hp : 0 < time n p) (hr : 0 < r) (small : r ≤ h.r/2)
    (room : c = r/8 * Real.exp (-h.L * time n p)) (φ : Space n → ℝ)
    (smooth : ContDiff ℝ 1 φ)
    (close : ∀ q, time n q ∈ Icc 0 (time n p) → |φ q - h.D q| ≤ c/4)
    (lower : ∀ q, time n q ∈ Icc 0 (time n p) → h.D q + c < h.r →
      ∀ w ∈ P.B (d.sol q), -(h.L * (h.D q + c/2)) ≤ fderiv ℝ φ q w) :
    Nonempty (Cutoff d p h.D r) := by
  have hc : 0 < c := by rw [room];positivity
  have ex (s : ℝ) (hs : 0 ≤ s) : Real.exp (-h.L*s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) hs)
  have cost : c ≤ r/8 := room.trans_le
    (mul_le_of_le_one_right (by positivity) (ex _ hp.le))
  have gate := h.test_smooth r c smooth
  refine ⟨⟨expNegInvGlue ∘ h.test r c φ,
    (expNegInvGlue.contDiff (n := 1)).comp gate,fun _ => expNegInvGlue.nonneg _,?_,?_,?_⟩⟩
  · intro q hq
    have live := past_time hp.le hq
    have hi := (abs_le.mp (close q live)).2
    rw [h.zero q hq] at hi
    have monotone := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left live.2 (neg_nonpos.mpr h.pos.le))
    apply expNegInvGlue.pos_of_pos
    unfold test
    linarith only [hi,hc,room,mul_le_mul_of_nonneg_left monotone hr.le]
  · intro q live out
    have upper := mul_le_of_le_one_right (by positivity : 0 ≤ r/2) (ex _ live.1)
    have negative : h.test r c φ q < 0 := by
      unfold test
      linarith only [upper,(abs_le.mp (close q live)).1,out,hc,hr]
    filter_upwards [(gate.continuous.tendsto q).eventually (Iio_mem_nhds negative)] with z hz
    exact expNegInvGlue.zero_of_nonpos (le_of_lt hz)
  · intro q live near w hw
    have inside : h.D q + c < h.r := by linarith only [near,cost,small,hr]
    have valid := Ioc_subset_Icc_self live
    exact gate_sign gate q w (h.test_sign smooth hc
      (h.unit _ valid (near.trans_le (by linarith only [small,hr])) _ hw)
      (close q valid) (lower _ valid inside _ hw))

theorem initial_cutoff (hp : time n p = 0) {r : ℝ} (hr : 0 < r) :
    Nonempty (Cutoff d p h.D r) := by
  have room : h.D p < r := (h.zero _ (self_past _ _ _)).trans_lt hr
  obtain ⟨R,hR,close⟩ := Metric.mem_nhds_iff.mp
    (h.cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds room))
  let φ : ContDiffBump p := ⟨R/4,R/2,by positivity,by linarith⟩
  refine ⟨⟨φ,φ.contDiff,φ.nonneg',?_,?_,?_⟩⟩
  · intro q hq
    rw [past_initial hp,mem_singleton_iff] at hq
    subst q
    exact φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)
  · intro q _ far
    have outside : R ≤ dist q p := le_of_not_gt fun inside =>
      (not_lt.mpr far) (close inside)
    have pos : φ.rOut < dist q p := (half_lt_self hR).trans_le outside
    filter_upwards [((continuous_id.dist continuous_const).tendsto q).eventually
      (Ioi_mem_nhds pos)] with z hz
    exact φ.zero_of_le_dist (le_of_lt hz)
  · intro q live
    exact False.elim (not_lt.mpr (live.2.trans_eq hp) live.1)

/-- A cutoff in any prescribed tube. The smoothness and the zero
germs hold in the whole ambient space, including at the two end times. -/
theorem cutoff (hp : 0 ≤ time n p) (r : ℝ) (hr : 0 < r) :
    ∃ r' ∈ Ioc 0 r, Nonempty (Cutoff d p h.D r') := by
  rcases hp.eq_or_lt with eq|pos
  · exact ⟨r,⟨hr,le_rfl⟩,h.initial_cutoff eq.symm hr⟩
  let a := min r (h.r/2)
  have ha : 0 < a := lt_min hr (half_pos h.radius)
  have c : 0 < a/8 * Real.exp (-h.L * time n p) := by positivity
  obtain ⟨u,room⟩ := h.choose_gauge pos c
  obtain ⟨φ,smooth,close,lower⟩ := u.smooth_barrier
  exact ⟨a,⟨ha,min_le_left _ _⟩,h.weighted pos ha (min_le_right _ _) room φ smooth close lower⟩

end
end Cusp.FullBoundary.Distance

#print axioms Cusp.FullBoundary.Distance.cutoff
