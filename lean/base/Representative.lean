import PhysicalLimit

/-!
# Independence of the approximating sequence

Two families represent the same initial datum when their interleaved
traces are Cauchy in the physical spatial norm. Local convergence on
the initial slice identifies their pointwise representatives as well.
Taking the larger of the two bounds at each positive distance from
breakdown gives a common comparison estimate. Local stability identifies
the fields up to the earlier terminal time. If the times differed, the
later solution would extend the earlier one through its singular point.
-/
namespace Cusp.StripNorm
open Set Filter SimpleWave Strip MeasureTheory
open scoped ContDiff Topology

def interleave {α : Type*} (u v : ℕ → α) (i : ℕ) : α :=
  if i%2 = 0 then u (i/2) else v (i/2)

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {base data V U : D → E} {Ω H : Set E}
  {c T S : ℝ} {Tᵢ Sᵢ : ℕ → ℝ} {W Y fᵢ gᵢ : ℕ → D → E}
  {s₁ s₂ ε₁ ε₂ m₁ m₂ M₁ M₂ B₁ B₂ L₁ L₂ : ℝ}

set_option maxHeartbeats 3100000 in
theorem Approximation.representative {data' : D → E}
    (app₁ : Approximation ax aux m base H c Tᵢ fᵢ W)
    (app₂ : Approximation ax aux m base H c Sᵢ gᵢ Y)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth₁ : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (smooth₂ : ∀ i, ContDiff ℝ ∞ (gᵢ i))
    (initial : SliceCauchy ax m (interleave fᵢ gᵢ) 0)
    (times₁ : Tendsto Tᵢ atTop (𝓝 T)) (times₂ : Tendsto Sᵢ atTop (𝓝 S))
    (first : LimitSolution ax aux m data W T V) (second : LimitSolution ax aux m data' Y S U)
    (path₁ : SingularPath ax V s₁ T ε₁ m₁ M₁ B₁ L₁)
    (path₂ : SingularPath ax U s₂ S ε₂ m₂ M₂ B₂ L₂)
    (hs₁ : 0 < s₁) (hsT : s₁ < T) (hs₂ : 0 < s₂) (hsS : s₂ < S) :
    T = S ∧ ∀ x, θ x ∈ Ico 0 T → V x = U x := by
  have together : Approximation ax aux m base H c (interleave Tᵢ Sᵢ)
      (interleave fᵢ gᵢ) (interleave W Y) := by
    constructor
    · intro i
      unfold interleave
      split
      · exact app₁.pos _
      · exact app₂.pos _
    · intro i
      unfold interleave
      split
      · exact app₁.trace _
      · exact app₂.trace _
    · intro i
      unfold interleave
      split
      · exact app₁.per _
      · exact app₂.per _
    · intro i
      unfold interleave
      split
      · exact app₁.smooth _
      · exact app₂.smooth _
    · intro i
      unfold interleave
      split
      · exact app₁.phys _
      · exact app₂.phys _
    · intro j hj
      obtain ⟨C,hC⟩ := app₁.bound j hj
      obtain ⟨D',hD⟩ := app₂.bound j hj
      refine ⟨max C D',?_⟩
      intro i
      unfold interleave
      split
      · intro v hv h
        obtain ⟨state,finite,bound⟩ := hC _ v hv h
        exact ⟨state,finite,bound.trans (le_max_left _ _)⟩
      · intro v hv h
        obtain ⟨state,finite,bound⟩ := hD _ v hv h
        exact ⟨state,finite,bound.trans (le_max_right _ _)⟩
  have live (r : ℝ) (hr : r < min T S) : ∀ᶠ i in atTop, r < interleave Tᵢ Sᵢ i := by
    obtain ⟨ht,hs⟩ := lt_min_iff.mp hr
    obtain ⟨j,hj⟩ := eventually_atTop.mp
      ((times₁.eventually (lt_mem_nhds ht)).and (times₂.eventually (lt_mem_nhds hs)))
    filter_upwards [eventually_ge_atTop (2*j)] with i hi
    have ok := hj (i/2) (by omega)
    unfold interleave
    split
    · exact ok.1
    · exact ok.2
  have smooth (i : ℕ) : ContDiff ℝ ∞ (interleave fᵢ gᵢ i) := by
    unfold interleave
    split
    · exact smooth₁ _
    · exact smooth₂ _
  have hT := hs₁.trans hsT
  have hS := hs₂.trans hsS
  have common := together.converges (T := min T S) stable compact safe hc live smooth initial
  have even : Tendsto (fun i : ℕ => 2*i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j] with i hi
    omega
  have odd : Tendsto (fun i : ℕ => 2*i+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j] with i hi
    omega
  have same (x : D) (hx : θ x ∈ Ico 0 (min T S)) : V x = U x := by
    have localValues := (common _ hx).2.1 x rfl
    have sm : ∀ᶠ i in atTop, ContinuousAt (interleave W Y i) x := by
      filter_upwards [live _ hx.2] with i hi
      exact (together.smooth i x ⟨hx.1,hi⟩).continuousAt
    have lim := (localValues.regular hx.1 sm).2
    have left : Tendsto (fun i => W i x) atTop (𝓝 (limitField (interleave W Y) x)) := by
      apply (lim.comp even).congr'
      refine Eventually.of_forall fun i => ?_
      change interleave W Y (2*i) x = W i x
      simp only [interleave,if_pos (show 2*i%2 = 0 by omega),show 2*i/2 = i by omega]
    have right : Tendsto (fun i => Y i x) atTop (𝓝 (limitField (interleave W Y) x)) := by
      apply (lim.comp odd).congr'
      refine Eventually.of_forall fun i => ?_
      change interleave W Y (2*i+1) x = Y i x
      simp only [interleave,if_neg (show ¬ (2*i+1)%2 = 0 by omega),show (2*i+1)/2 = i by omega]
    obtain ⟨ht,hs⟩ := lt_min_iff.mp hx.2
    exact (tendsto_nhds_unique (first.values x ⟨hx.1,ht⟩) left).trans
      (tendsto_nhds_unique right (second.values x ⟨hx.1,hs⟩))
  rcases lt_trichotomy T S with lt|eq|gt
  · rw [min_eq_left lt.le] at same
    exact (first.conflict second lt path₁ hsT hs₁ same).elim
  · rw [min_eq_left eq.le] at same
    exact ⟨eq,same⟩
  · rw [min_eq_right gt.le] at same
    exact (second.conflict first gt path₂ hsS hs₂ (fun x hx => (same x hx).symm)).elim

end Cusp.StripNorm
