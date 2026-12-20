import CoreData

/-!
# A physical corridor fixed by the reference wave

Use the trajectories of four fixed labels as the boundaries. At first
compression only the central label has zero spacing. The two inner
trajectories are therefore separated there, and the two outer intervals
keep a positive spacing for a short time beyond first compression.
-/
namespace Cusp.SimpleWave.Reference
open Set Filter Frame Normal StripNorm
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

def track (ref : Reference b f w x₀ K) (s a : ℝ) :=
  ref.ξ a + s * (w ∘ ref.ξ) a

def corridor (ref : Reference b f w x₀ K) : Corridor where
  m s := ref.track s (-(3*ref.r/2))
  M s := ref.track s (3*ref.r/2)
  left s := ref.track s (-(ref.r/4))
  right s := ref.track s (ref.r/4)
  cm := continuous_const.add (continuous_id.mul continuous_const)
  cM := continuous_const.add (continuous_id.mul continuous_const)
  cl := continuous_const.add (continuous_id.mul continuous_const)
  cr := continuous_const.add (continuous_id.mul continuous_const)

variable [Fintype ι]

theorem track_deriv (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) (s a : ℝ) :
    HasDerivAt (ref.track s) (deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a) a :=
  ((contDiff_infty_iff_deriv.mp ref.smooth).1 a).hasDerivAt.add
    (((contDiff_infty_iff_deriv.mp (wave.speed.comp ref.smooth)).1 a).hasDerivAt.const_mul s)

set_option maxHeartbeats 2400000 in
theorem corridor_time (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
      let T := Plane.T w x₀
      (∀ a ∈ Icc (-(3*ref.r/2)) (3*ref.r/2), 0 < deriv (ref.track (T-τ)) a) ∧
      ∀ s ∈ Icc (T-τ) (T+τ), ref.corridor.left s ≤ ref.corridor.right s ∧
        (∀ a ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)), 0 < deriv (ref.track s) a) ∧
        (∀ a ∈ Icc (ref.r/4) (3*ref.r/2), 0 < deriv (ref.track s) a) := by
  let T := Plane.T w x₀
  have small : 0 < ref.r/4 := by linarith only [ref.width]
  have reach (a : ℝ) (ha : |a| ≤ 3*ref.r/2) : |a| < 2*ref.r :=
    ha.trans_lt (by linarith only [ref.width])
  have terminal (a : ℝ) (ha : |a| < 2*ref.r) (hne : a ≠ 0) :
      0 < deriv (ref.track T) a := by
    rw [(ref.track_deriv wave T a).deriv]
    exact (mul_pos ref.low (sq_pos_of_ne_zero hne)).trans_le (ref.quadratic a ha).1
  have cont : Continuous (ref.track T) :=
    continuous_iff_continuousAt.mpr fun a => (ref.track_deriv wave T a).continuousAt
  have left : StrictMonoOn (ref.track T) (Icc (-(ref.r/4)) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    apply terminal a _ ha.2.ne
    rw [abs_lt]
    constructor <;> linarith only [ha.1,ha.2,ref.width]
  have right : StrictMonoOn (ref.track T) (Icc 0 (ref.r/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    apply terminal a _ ha.1.ne'
    rw [abs_lt]
    constructor <;> linarith only [ha.1,ha.2,ref.width]
  have neg : -(ref.r/4) < 0 := neg_neg_of_pos small
  have gap : ref.corridor.left T < ref.corridor.right T :=
    (left (left_mem_Icc.mpr neg.le) (right_mem_Icc.mpr neg.le) neg).trans
      (right (left_mem_Icc.mpr small.le) (right_mem_Icc.mpr small.le) small)
  have order : ∀ᶠ s in 𝓝 T, ref.corridor.left s < ref.corridor.right s :=
    ref.corridor.cl.continuousAt.eventually_lt ref.corridor.cr.continuousAt gap
  have error : Continuous (fun s : ℝ => |s-T| * (2*ref.c)) :=
    (continuous_id.sub continuous_const).abs.mul continuous_const
  have close : ∀ᶠ s in 𝓝 T, |s-T| * (2*ref.c) < ref.lower * (ref.r/4)^2 := by
    refine (error.tendsto T).eventually (gt_mem_nhds ?_)
    rw [sub_self,abs_zero,zero_mul]
    exact mul_pos ref.low (pow_pos small 2)
  obtain ⟨d,hd,window⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (order.and close)
  refine ⟨min ref.r d,lt_min ref.width hd,min_le_left _ _,?_⟩
  intro τ hτ hδ
  constructor
  · intro a ha
    rw [(ref.track_deriv wave _ a).deriv]
    have h := (ref.spacing (reach a (abs_le.mpr ha)) (sub_le_self T hτ.le)).1
    change ref.lower*a^2 + ref.c*(T-(T-τ)) ≤ deriv ref.ξ a + (T-τ)*deriv (w ∘ ref.ξ) a at h
    rw [sub_sub_cancel] at h
    exact (add_pos_of_nonneg_of_pos (mul_nonneg ref.low.le (sq_nonneg _))
      (mul_pos ref.positive hτ)).trans_le h
  intro s hs
  have dist : |s-T| ≤ τ := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2]
  obtain ⟨ordered,loss⟩ := window (show s ∈ Metric.closedBall T d by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact dist.trans (hδ.trans (min_le_right _ _)))
  have positive (a : ℝ) (lo : ref.r/4 ≤ |a|) (hi : |a| ≤ 3*ref.r/2) :
      0 < deriv (ref.track s) a := by
    have ha := reach a hi
    have hsq : (ref.r/4)^2 ≤ a^2 :=
      (pow_le_pow_left₀ small.le lo 2).trans_eq (sq_abs a)
    have base : ref.lower*(ref.r/4)^2 ≤ deriv ref.ξ a + T * deriv (w ∘ ref.ξ) a :=
      (mul_le_mul_of_nonneg_left hsq ref.low.le).trans (ref.quadratic a ha).1
    obtain ⟨slow,fast⟩ := ref.band a ha
    have speed : |deriv (w ∘ ref.ξ) a| ≤ 2*ref.c := by
      rw [abs_le]
      constructor <;> linarith only [slow,fast,ref.positive]
    have shift : |(s-T)*deriv (w ∘ ref.ξ) a| ≤ |s-T| * (2*ref.c) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left speed (abs_nonneg _)
    rw [(ref.track_deriv wave s a).deriv]
    linarith only [base,loss,(abs_le.mp shift).1]
  refine ⟨ordered.le,?_,?_⟩
  · intro a ha
    have hneg := ha.2.trans (neg_nonpos.mpr small.le)
    apply positive a <;> rw [abs_of_nonpos hneg] <;> linarith only [ha.1,ha.2]
  · intro a ha
    have hpos := abs_of_nonneg (small.le.trans ha.1)
    exact positive a (ha.1.trans_eq hpos.symm) (hpos.trans_le ha.2)

end
end Cusp.SimpleWave.Reference
