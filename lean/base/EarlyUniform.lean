import GlobalData

/-!
# Uniform bounds on the first cylinder

For a prescribed mass tolerance we choose the initial radius before
choosing the perturbation or its solution. Spatial embedding converts
the mass bound on each time slice into a state bound with half of the
reference margin. The same radius works throughout the closed interval.
-/
namespace Cusp.Reg
open Set Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν : ℝ}

set_option maxHeartbeats 1700000 in
theorem Geometry.early_uniform (geo : Geometry ax pre b A ν) (start : pre.start = 0)
    {p d : ℝ} (left : pre.lo ax.k < p-(d+ν*pre.stop)) (right : p+(d+ν*pre.stop) < pre.up ax.k)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    {V g : D → E} (ref : Segment ax pre g pre.stop V) (room : pre.Reference V)
    (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
      (∀ x, θ x = 0 → d ≤ |l x-p| → f x = g x) →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L f g 0 ≤ δ^2 →
      ∀ U, Segment ax pre f pre.stop U → Live pre ax.k U V ∧
        ∀ s ∈ Icc 0 pre.stop,
          (∀ z, U (liftCell pre.lo pre.up (Axes.origin e t) ax.L s z) ∈
            Metric.closedBall (V (liftCell pre.lo pre.up (Axes.origin e t) ax.L s z)) (pre.gap/2)) ∧
          mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V s ≤ η^2 := by
  obtain ⟨G,ε,hG,hε,compare⟩ := pre.sys.comparison pre.chart pre.order pre.times pre.pos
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
  intro f hf outside small U sol
  have actual := sol.cauchy start
  have plane := ref.cauchy start
  have span (i : κ) (hi : i ≠ t) : ∃ w, ax.L w = e i := by
    rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse j⟩
  have init : mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V pre.start ≤ δ^2 := by
    rw [← start] at small
    exact (actual.mass_eq plane span hf hg).le.trans small
  have times : 0 ≤ pre.stop := start ▸ pre.times
  obtain ⟨u,hu,us⟩ := sol.padded
  obtain ⟨v,hv,vs⟩ := ref.padded
  have faces := geo.early_faces (lt_min hu hv) (right_mem_Icc.mpr times) left right widths
    (us.restrict (Icc_subset_Icc (neg_le_neg (min_le_left u v))
      (add_le_add le_rfl (min_le_left u v))))
    (vs.restrict (Icc_subset_Icc (neg_le_neg (min_le_right u v))
      (add_le_add le_rfl (min_le_right u v))))
    (fun z hz far => (sol.trace z hz).trans ((outside z hz far).trans (ref.trace z hz).symm))
  have regular : pre.sys.Regular pre.lo pre.up (Axes.origin e t) ax.L
      pre.start pre.stop pre.gap U V :=
    ⟨actual.smooth,plane.smooth,actual.solves,plane.solves,by rwa [start],room.margin,room.ref⟩
  refine ⟨actual.live plane room
    (transverse_of_period ax _ _ _ _ widths us.per us.per)
    (transverse_of_period ax _ _ _ _ widths vs.per vs.per),?_⟩
  intro s hs
  have growth := (compare U V regular (init.trans bounds.1) s (by rwa [start])).1
  have bound : mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V s ≤ μ^2 :=
    growth.trans ((mul_le_mul_of_nonneg_left init hG.le).trans bounds.2)
  refine ⟨?_,bound.trans (pow_le_pow_left₀ hμ.le (min_le_left _ _) 2)⟩
  intro z
  rw [Metric.mem_closedBall,dist_eq_norm]
  have rt := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq hμ.le)
  have val := embed (Axes.origin e t s) U V us.smooth vs.smooth [] (by simp) (by simp) z
  exact val.trans ((mul_le_mul_of_nonneg_left rt hB).trans pointwise)

end Cusp.Reg
