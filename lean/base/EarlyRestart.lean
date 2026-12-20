import EarlyGlue
import EarlyCylinder

/-!
# Local existence on each slice before the entrance

The input supplies a solution near one time slice. It only involves the
values and the spatial mass of the data on that slice. Finite propagation
gives the required exterior trace at every restart. Agreement of the two
solutions on the overlap then lets us extend the original segment.
-/
namespace Cusp.Reg
open Set Entry Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq κ] [Fintype κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {f g V : D → E} {ν p d η : ℝ}

/-- One duration works for all the indicated data at all restart times. -/
def EarlySolve (ax : Axes e t a y θ l lo up R)
    (pre : Region e t (Axes.origin e t) ax.L E k N L)
    (V : D → E) (η p d ν : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ s ∈ Icc 0 pre.stop, ∀ g : D → E, ContDiff ℝ ∞ g →
    (∀ i, Function.Periodic g (ax.period i)) →
    (∀ x, θ x = s → d+ν*s < |l x-p| → g x = V x) →
    (∀ z, g (liftCell pre.lo pre.up (Axes.origin e t) ax.L s z) ∈
      Metric.closedBall (V (liftCell pre.lo pre.up (Axes.origin e t) ax.L s z)) (pre.gap/2)) →
    mass e t N pre.lo pre.up (Axes.origin e t) ax.L g V s ≤ η^2 →
    ∃ W, Tube ax pre (s-ρ) (s+ρ) W ∧ ∀ x, θ x = s → W x = g x

variable [Fintype ι]

theorem Geometry.local_advance (geo : Geometry ax pre b A ν)
    (href : Segment ax pre g pre.stop V) (solve : EarlySolve ax pre V η p d ν)
    (outside : ∀ x, θ x = 0 → d ≤ |l x-p| → f x = g x)
    (init : ∃ U, Segment ax pre f 0 U) :
    LocalAdvance ax pre V η f := by
  obtain ⟨ρ,hρ,step⟩ := solve
  refine ⟨ρ/2,half_pos hρ,init,?_⟩
  intro s hs U seg room small
  have agree (x : D) (hx : θ x = s) (far : d+ν*s < |l x-p|) : U x = V x := by
    obtain ⟨u,hu,old⟩ := seg.padded
    obtain ⟨v,hv,ref⟩ := href.padded
    have pad := lt_min hu hv
    have first : (0:ℝ) ∈ Ioo (-(min u v)) (s+min u v) :=
      ⟨neg_neg_of_pos pad,add_pos_of_nonneg_of_pos hs.1 pad⟩
    have here : θ x ∈ Ioo (-(min u v)) (s+min u v) := by
      rw [hx]
      exact ⟨first.1.trans_le hs.1,lt_add_of_pos_right _ pad⟩
    have dist : d+ν*|θ x-0| < |l x-p| := by rwa [hx,sub_zero,abs_of_nonneg hs.1]
    exact (geo.outside
      (old.restrict (Icc_subset_Icc (neg_le_neg (min_le_left u v))
        (add_le_add le_rfl (min_le_left u v))))
      (ref.restrict (Icc_subset_Icc (neg_le_neg (min_le_right u v))
        (add_le_add hs.2 (min_le_right u v)))) first
      (fun z hz h => (seg.trace z hz).trans ((outside z hz h).trans (href.trace z hz).symm))
      here dist).eq_of_nhds
  obtain ⟨W,new,trace⟩ := step s hs U seg.tube.smooth seg.tube.per agree room small
  exact geo.early_glue hs hρ seg new trace

/-- The initial mass alone implies the pointwise condition for the first step. -/
theorem Geometry.automatic_advance [CompleteSpace E] (geo : Geometry ax pre b A ν)
    (start : pre.start = 0) (href : Segment ax pre g pre.stop V)
    (hg : ContDiff ℝ ∞ g) (hη : 0 < η) (solve : EarlySolve ax pre V η p d ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
      (∀ i, Function.Periodic f (ax.period i)) →
      (∀ x, θ x = 0 → d ≤ |l x-p| → f x = g x) →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L f g 0 ≤ δ^2 →
      LocalAdvance ax pre V η f := by
  let o := Axes.origin e t
  have span (i : κ) (hi : i ≠ t) : ∃ w, ax.L w = e i := by
    rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse j⟩
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) pre.chart.widths ax.L e t pre.dir
    pre.sys.spatial pre.chart.normal pre.order
  let δ := min η ((pre.gap/2)/(1+B))
  have hδ : 0 < δ := lt_min hη (div_pos (half_pos pre.pos) (by positivity))
  have pointwise : B*δ ≤ pre.gap/2 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
      (show δ ≤ (pre.gap/2)/(1+B) from min_le_right _ _)
    rw [mul_comm B]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le).trans bound
  refine ⟨δ,hδ,?_⟩
  intro f hf hper outside small
  apply geo.local_advance href solve outside
  have trace (z) (_ : z ∈ Icc pre.lo pre.up) : V (o 0 + ax.L z) = g (o 0 + ax.L z) :=
    href.trace _ (by simp [o,Axes.origin,ax.horizontal])
  have eq (z : Icc pre.lo pre.up) :
      spatialDensity e t N f V (o 0 + ax.L z.val) =
      spatialDensity e t N f g (o 0 + ax.L z.val) := by
    refine Finset.sum_congr rfl ?_
    intro α hα
    rw [slice_words_Icc (o := o 0) span href.tube.smooth hg pre.chart.widths trace α
      (Cell.mem_spatialWords.mp hα).2 z.val z.property]
  have bound : mass e t N pre.lo pre.up o ax.L f V 0 ≤ δ^2 := by
    unfold mass
    simp only [eq]
    exact small
  have room (z) : f (liftCell pre.lo pre.up o ax.L 0 z) ∈
      Metric.closedBall (V (liftCell pre.lo pre.up o ax.L 0 z)) (pre.gap/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have root := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq hδ.le)
    have val := embed (o 0) f V hf href.tube.smooth [] (by simp) (by simp) z
    exact val.trans ((mul_le_mul_of_nonneg_left root hB).trans pointwise)
  have same (x : D) (hx : θ x = 0) (far : d+ν*0 < |l x-p|) : f x = V x := by
    rw [mul_zero,add_zero] at far
    exact (outside x hx far.le).trans (href.trace x hx).symm
  have stop : 0 ≤ pre.stop := start ▸ pre.times
  obtain ⟨ρ,hρ,step⟩ := solve
  obtain ⟨W,new,initial⟩ := step 0 (left_mem_Icc.mpr stop) f hf hper same room
    (bound.trans (pow_le_pow_left₀ hδ.le (min_le_left _ _) 2))
  rw [zero_sub] at new
  exact ⟨W,⟨ρ,hρ,new⟩,initial⟩

end Cusp.Reg
