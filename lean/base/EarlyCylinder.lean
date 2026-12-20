import EarlyBound
import EarlyFaces
import InitialMass

/-!
# Continuing the physical solution to the entrance time

A segment includes a small open time margin at both ends. This permits
the finite propagation argument on the longitudinal faces even at the
initial and final times of the segment. For every segment we compare the
solution with the same reference starting at time zero. The growth
factor therefore occurs only once, regardless of the number of steps.
-/
namespace Cusp.Reg
open Set Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {f U : D → E} {h : ℝ}

structure Segment (ax : Axes e t a y θ l lo up R)
    (pre : Region e t (Axes.origin e t) ax.L E k N L)
    (f : D → E) (h : ℝ) (U : D → E) : Prop where
  padded : ∃ ε : ℝ, 0 < ε ∧ Tube ax pre (-ε) (h+ε) U
  trace : ∀ x, θ x = 0 → U x = f x

theorem Segment.tube (sol : Segment ax pre f h U) : Tube ax pre 0 h U := by
  obtain ⟨ε,he,step⟩ := sol.padded
  exact step.restrict (Icc_subset_Icc (neg_nonpos.mpr he.le) (le_add_of_nonneg_right he.le))

theorem Segment.cauchy (sol : Segment ax pre f pre.stop U) (start : pre.start = 0) :
    pre.Cauchy f U := by
  have clock (s : ℝ) (w : Point n) : θ (Axes.origin e t s + ax.L w) = s := by
    simp [Axes.origin,ax.time,ax.horizontal]
  refine ⟨sol.tube.smooth,?_,fun w _ => sol.trace _ ((clock pre.start w).trans start)⟩
  intro s hs z
  rw [start] at hs
  exact (sol.tube.phys _ (by rw [liftCell,clock]; exact hs)).2

variable [DecidableEq κ] [Fintype κ]

/-- The continuation hypothesis involves only the state and the spatial
mass at the current time. The step size can depend on the initial datum. -/
def LocalAdvance (ax : Axes e t a y θ l lo up R)
    (pre : Region e t (Axes.origin e t) ax.L E k N L) (g : D → E) (η : ℝ) (f : D → E) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ (∃ U, Segment ax pre f 0 U) ∧
    ∀ h ∈ Icc 0 pre.stop, ∀ U, Segment ax pre f h U →
      (∀ z, U (liftCell pre.lo pre.up (Axes.origin e t) ax.L h z) ∈
        Metric.closedBall (g (liftCell pre.lo pre.up (Axes.origin e t) ax.L h z)) (pre.gap/2)) →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L U g h ≤ η^2 →
      ∃ U', Segment ax pre f (min pre.stop (h+ρ)) U'

variable [Fintype ι] [CompleteSpace E] {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν : ℝ}

set_option maxHeartbeats 2900000 in
theorem Geometry.advance (geo : Geometry ax pre b A ν) (start : pre.start = 0)
    {p d : ℝ} (left : pre.lo ax.k < p-(d+ν*pre.stop)) (right : p+(d+ν*pre.stop) < pre.up ax.k)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    {V g : D → E} (ref : Segment ax pre g pre.stop V) (room : pre.Reference V)
    (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
      (∀ x, θ x = 0 → d ≤ |l x-p| → f x = g x) → LocalAdvance ax pre V η f →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L f g 0 ≤ δ^2 →
      ∃ U, Segment ax pre f pre.stop U ∧ pre.Cauchy f U ∧ Live pre ax.k U V := by
  let o := Axes.origin e t
  have times : 0 ≤ pre.stop := start ▸ pre.times
  have span (i : κ) (hi : i ≠ t) : ∃ w, ax.L w = e i := by
    rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse j⟩
  have plane := ref.cauchy start
  obtain ⟨G,ε,hG,hε,compare⟩ :=
    pre.sys.prefix_comparison pre.chart pre.order pre.times pre.pos
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) pre.chart.widths ax.L e t pre.dir
    pre.sys.spatial pre.chart.normal pre.order
  let μ := min η ((pre.gap/2)/(1+B))
  have hμ : 0 < μ := lt_min hη (div_pos (half_pos pre.pos) (by positivity))
  have pointwise : B*μ ≤ pre.gap/2 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
      (show μ ≤ (pre.gap/2)/(1+B) from min_le_right _ _)
    rw [mul_comm B]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hμ.le).trans bound
  obtain ⟨δ,hδ,size⟩ := shrink_small hG hε hμ
  have bounds : δ^2 ≤ ε ∧ G*δ^2 ≤ μ^2 := by
    simpa using size 1 δ zero_le_one le_rfl hδ.le le_rfl
  refine ⟨δ,hδ,?_⟩
  intro f hf outside flow small
  obtain ⟨ρ,hρ,initial,extend⟩ := flow
  have step (h : ℝ) (hh : h ∈ Icc 0 pre.stop) (U : D → E) (sol : Segment ax pre f h U) :
      ∃ U', Segment ax pre f (min pre.stop (h+ρ)) U' := by
    have time : h ∈ Icc pre.start pre.stop := by rwa [start]
    have sub : Icc pre.start h ⊆ Icc pre.start pre.stop := Icc_subset_Icc_right hh.2
    have actual : (pre.withStop h time.1).Cauchy f U := by
      refine ⟨sol.tube.smooth,?_,?_⟩
      · intro s hs z
        apply (sol.tube.phys _ _).2
        change s ∈ Icc pre.start h at hs
        rw [start] at hs
        simpa [Region.withStop,liftCell,Axes.origin,ax.time,ax.horizontal] using hs
      · intro z _
        apply sol.trace
        simp [Region.withStop,Axes.origin,ax.time,ax.horizontal,start]
    have short : (pre.withStop h time.1).Cauchy g V :=
      ⟨plane.smooth,fun τ hτ => plane.solves τ (sub hτ),plane.trace⟩
    have init : mass e t N pre.lo pre.up o ax.L U V pre.start ≤ δ^2 := by
      rw [← start] at small
      exact (actual.mass_eq short span hf hg).le.trans small
    obtain ⟨u,hu,us⟩ := sol.padded
    obtain ⟨v,hv,vs⟩ := ref.padded
    have faces := geo.early_faces (lt_min hu hv) hh left right widths
      (us.restrict (Icc_subset_Icc (neg_le_neg (min_le_left u v))
        (add_le_add le_rfl (min_le_left u v))))
      (vs.restrict (Icc_subset_Icc (neg_le_neg (min_le_right u v))
        (add_le_add hh.2 (min_le_right u v))))
      (fun z hz far => (sol.trace z hz).trans ((outside z hz far).trans (ref.trace z hz).symm))
    have reg : pre.sys.Regular pre.lo pre.up o ax.L pre.start h pre.gap U V :=
      ⟨actual.smooth,plane.smooth,actual.solves,short.solves,by rwa [start],
        fun τ hτ => room.margin τ (sub hτ),fun τ hτ => room.ref τ (sub hτ)⟩
    have growth := (compare U V h time reg (init.trans bounds.1) h ⟨time.1,le_rfl⟩).1
    have bound : mass e t N pre.lo pre.up o ax.L U V h ≤ μ^2 :=
      growth.trans ((mul_le_mul_of_nonneg_left init hG.le).trans bounds.2)
    have rt := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq hμ.le)
    refine extend h hh U sol ?_ (bound.trans (pow_le_pow_left₀ hμ.le (min_le_left _ _) 2))
    intro z
    rw [Metric.mem_closedBall,dist_eq_norm]
    have val := embed (o h) U V actual.smooth plane.smooth [] (by simp) (by simp) z
    exact val.trans ((mul_le_mul_of_nonneg_left rt hB).trans pointwise)
  have reach (m : ℕ) : ∃ h ∈ Icc 0 pre.stop, (∃ U, Segment ax pre f h U) ∧
      (h = pre.stop ∨ m*ρ ≤ h) := by
    induction m with
    | zero => exact ⟨0,⟨le_rfl,times⟩,initial,Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨h,hh,⟨U,sol⟩,done⟩ := ih
      rcases done with done | past
      · exact ⟨h,hh,⟨U,sol⟩,Or.inl done⟩
      refine ⟨min pre.stop (h+ρ),⟨le_min times (add_nonneg hh.1 hρ.le),min_le_left _ _⟩,
        step h hh U sol,?_⟩
      rcases le_total pre.stop (h+ρ) with order | order
      · exact Or.inl (min_eq_left order)
      · right
        rw [min_eq_right order,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_right past ρ
  obtain ⟨m,hm⟩ := exists_nat_gt (pre.stop/ρ)
  obtain ⟨h,hh,⟨U,sol⟩,last⟩ := reach m
  have finish : h = pre.stop := last.resolve_right fun past =>
    (not_le_of_gt ((div_lt_iff₀ hρ).mp hm)) (past.trans hh.2)
  subst h
  have u := sol.cauchy start
  exact ⟨U,sol,u,u.live plane room
    (transverse_of_period ax _ _ _ _ widths sol.tube.per sol.tube.per)
    (transverse_of_period ax _ _ _ _ widths ref.tube.per ref.tube.per)⟩

end Cusp.Reg
