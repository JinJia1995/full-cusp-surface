import Representative
import PrefixLimit

/-!
# Uniqueness of the lifespan and of the classical representative

For two families with Cauchy interleaved initial traces, convergence on
each common prefix identifies the limits of their even and odd terms.
We use this argument both for two subsequences of a single family and
for two different approximations of the same initial datum. In either
case a later terminal time would extend the earlier field through a
point where its directional derivative diverges.
-/

namespace Cusp.StripNorm
open Set Filter Chain Entry Weights Normal SimpleWave Strip MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {base data V U : D → E} {Ω H : Set E}
  {s T S r c δ tstar Δ ε m₀ M₀ B Lp : ℝ} {Tᵢ Sᵢ : ℕ → ℝ} {W Y fᵢ gᵢ : ℕ → D → E}
  {s₁ s₂ ε₁ ε₂ m₁ m₂ M₁ M₂ B₁ B₂ L₁ L₂ : ℝ}
  [Fintype κ] [DecidableEq κ]

theorem ClassicalLimit.conflict {data' : D → E} (_first : ClassicalLimit ax aux m data W T V)
    (second : ClassicalLimit ax aux m data' Y S U) (hTS : T < S)
    (path : SingularPath ax V s T ε m₀ M₀ B Lp) (hsT : s < T) (hs : 0 < s)
    (same : ∀ x, θ x ∈ Ico 0 T → V x = U x) : False := by
  obtain ⟨z,p,_,no⟩ := path.no_extension hsT
  have inside : θ (ax.labelLine T z p) ∈ Ioo 0 S := by
    rw [(ax.labelLine_coord T z p).1]
    exact ⟨hs.trans hsT,hTS⟩
  apply no U (second.regular _ inside)
  exact Eventually.of_forall fun x hx => (same x ⟨hs.le.trans hx.1.le,hx.2⟩).symm

theorem ClassicalLimit.moving (sol : ClassicalLimit ax aux m data W T base)
    (v : ℝ) (hv : v ∈ Ioo 0 T) (zᵢ : ℕ → Icc lo up) (z : Icc lo up)
    (hz : Tendsto zᵢ atTop (𝓝 z)) (x : ℝ) :
    Tendsto (fun i => directional e a (W i) (ax.labelLine v (zᵢ i) x))
      atTop (𝓝 (directional e a base (ax.labelLine v z x))) := by
  have point : Tendsto (fun i => ax.labelLine v (zᵢ i) x) atTop (𝓝 (ax.labelLine v z x)) :=
    (ax.cylinder_continuous.tendsto (v,x,z)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz))
  exact sol.jets _ (by rwa [(ax.labelLine_coord v z x).1]) _ point (e a)

set_option maxHeartbeats 3100000 in
theorem shared_prefix {data' : D → E}
    (app₁ : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (app₂ : PastApproximation ax aux m base H c Sᵢ gᵢ Y)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth₁ : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (smooth₂ : ∀ i, ContDiff ℝ ∞ (gᵢ i))
    (initial : SliceCauchy ax m (interleave fᵢ gᵢ) 0)
    (times₁ : Tendsto Tᵢ atTop (𝓝 T)) (times₂ : Tendsto Sᵢ atTop (𝓝 S))
    (first : ClassicalLimit ax aux m data W T V) (second : ClassicalLimit ax aux m data' Y S U) :
    ∀ x, θ x ∈ Ico 0 (min T S) → V x = U x := by
  have together : PastApproximation ax aux m base H c (interleave Tᵢ Sᵢ)
      (interleave fᵢ gᵢ) (interleave W Y) := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro i; unfold interleave; split
      · exact app₁.pos _
      · exact app₂.pos _
    · intro i; unfold interleave; split
      · exact app₁.trace _
      · exact app₂.trace _
    · intro i; unfold interleave; split
      · exact app₁.per _
      · exact app₂.per _
    · intro i; unfold interleave; split
      · exact app₁.smooth _
      · exact app₂.smooth _
    · intro i; unfold interleave; split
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
    · intro i; unfold interleave; split
      · exact app₁.past _
      · exact app₂.past _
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
  intro x hx
  have localValues := (common _ hx).1 x rfl
  have sm : ∀ᶠ i in atTop, ContinuousAt (interleave W Y i) x := by
    filter_upwards [live _ hx.2] with i hi
    exact (together.past i x hi).continuousAt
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

set_option maxHeartbeats 1600000 in
theorem PastApproximation.same_limit (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x)))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {T S : ℝ} (hT : 0 < T)
    (times : Tendsto (Tᵢ ∘ φ) atTop (𝓝 T)) (times' : Tendsto (Tᵢ ∘ ψ) atTop (𝓝 S))
    (le : T ≤ S) :
    ∀ x, θ x ∈ Ico 0 T → limitField (W ∘ φ) x = limitField (W ∘ ψ) x := by
  have inter : SliceCauchy ax m (interleave (fᵢ ∘ φ) (fᵢ ∘ ψ)) 0 := by
    intro η hη
    obtain ⟨M,tail⟩ := initial η hη
    have pick (i : ℕ) (hi : 2*M ≤ i) :
        ∃ j ≥ M, interleave (fᵢ ∘ φ) (fᵢ ∘ ψ) i = fᵢ j := by
      have large : M ≤ i/2 := by omega
      unfold interleave
      split
      · exact ⟨φ (i/2),large.trans (hφ.id_le _),rfl⟩
      · exact ⟨ψ (i/2),large.trans (hψ.id_le _),rfl⟩
    refine ⟨2*M,?_⟩
    intro i hi j hj
    obtain ⟨p,hp,ep⟩ := pick i hi
    obtain ⟨q,hq,eq⟩ := pick j hj
    rw [ep,eq]
    exact tail p hp q hq
  have one := (app.comp φ).solution stable compact safe hc hT times (fun i => smooth (φ i))
    (initial.subseq hφ) (data := data) (fun x hx => (trace x hx).comp hφ.tendsto_atTop)
  have two := (app.comp ψ).solution stable compact safe hc (hT.trans_le le) times'
    (fun i => smooth (ψ i)) (initial.subseq hψ) (data := data)
    (fun x hx => (trace x hx).comp hψ.tendsto_atTop)
  simpa only [min_eq_left le] using shared_prefix (app.comp φ) (app.comp ψ) stable compact safe
    hc (fun i => smooth (φ i)) (fun i => smooth (ψ i)) inter times times' one two

set_option maxHeartbeats 4400000 in
theorem PastApproximation.physical_limit (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x)))
    (hs : 0 < s) (hδ : 0 < δ) (hε : 0 < ε) (hm : 0 < m₀) (hM : 0 < M₀)
    (interval : ∀ i, Tᵢ i ∈ Icc (s+δ) r) (error : ∀ i, |Tᵢ i-tstar| ≤ Δ)
    (paths : ∀ i, ContactPath ax (W i) s (Tᵢ i) ε m₀ M₀ B Lp) :
    ∃ T V, T ∈ Icc (s+δ) r ∧ |T-tstar| ≤ Δ ∧ Tendsto Tᵢ atTop (𝓝 T) ∧
      ClassicalLimit ax aux m data W T V ∧ SingularPath ax V s T (ε/2) m₀ M₀ B Lp ∧
      ∃ z : Icc lo up, ∃ p : ℝ, |p| ≤ B ∧ ∀ F : D → E,
        ContDiffAt ℝ 1 F (ax.labelLine T z p) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z p), θ x ∈ Ioo s T → F x = V x) := by
  have sol (φ : ℕ → ℕ) (mono : StrictMono φ) (T : ℝ) (pos : 0 < T)
      (lim : Tendsto (Tᵢ ∘ φ) atTop (𝓝 T)) :=
    (app.comp φ).solution stable compact safe hc pos lim (fun i => smooth (φ i))
      (initial.subseq mono) (data := data)
      (fun x hx => (trace x hx).comp mono.tendsto_atTop)
  have select (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (T : ℝ), StrictMono ψ ∧ T ∈ Icc (s+δ) r ∧ |T-tstar| ≤ Δ ∧
        Tendsto (Tᵢ ∘ (φ ∘ ψ)) atTop (𝓝 T) ∧
        SingularPath ax (limitField (W ∘ (φ ∘ ψ))) s T (ε/2) m₀ M₀ B Lp := by
    obtain ⟨ψ,T,hψ,time,err,lim,path⟩ := path_limit ax hδ hε hm hM
      (Tᵢ ∘ φ) (W ∘ φ) (fun i => interval (φ i)) (fun i => error (φ i)) (fun i => paths (φ i))
    have ht := (lt_add_of_pos_right s hδ).trans_le time.1
    have first := sol (φ ∘ ψ) (hφ.comp hψ) T (hs.trans ht) lim
    exact ⟨ψ,T,hψ,time,err,lim,path _ fun v hv => first.moving v ⟨hs.trans_le hv.1,hv.2⟩⟩
  obtain ⟨φ,T,hφ,time,err,lim,path⟩ := select id strictMono_id
  have ht := (lt_add_of_pos_right s hδ).trans_le time.1
  have full : Tendsto Tᵢ atTop (𝓝 T) := by
    refine time_selection interval ?_ φ hφ T lim
    intro α β hα hβ U V one two lt
    obtain ⟨ψ,S,hψ,window,_,clock,contact⟩ := select α hα
    have eq : U = S := tendsto_nhds_unique (one.comp hψ.tendsto_atTop) clock
    subst U
    have hsS := (lt_add_of_pos_right s hδ).trans_le window.1
    have hS := hs.trans hsS
    have short := sol (α ∘ ψ) (hα.comp hψ) S hS clock
    have long := sol β hβ V (hS.trans lt) two
    exact short.conflict long lt contact hsS hs (app.same_limit stable compact safe hc smooth
      initial trace (hα.comp hψ) hβ hS clock two lt.le)
  have solution := app.solution stable compact safe hc (hs.trans ht) full smooth initial trace
  have same := app.same_limit stable compact safe hc smooth initial trace
    hφ strictMono_id (hs.trans ht) lim full le_rfl
  have singular := path.transfer hs ht same
  exact ⟨T,limitField W,time,err,full,solution,singular,singular.no_extension ht⟩

set_option maxHeartbeats 3100000 in
theorem PastApproximation.representative {data' : D → E}
    (app₁ : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (app₂ : PastApproximation ax aux m base H c Sᵢ gᵢ Y)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth₁ : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (smooth₂ : ∀ i, ContDiff ℝ ∞ (gᵢ i))
    (initial : SliceCauchy ax m (interleave fᵢ gᵢ) 0)
    (times₁ : Tendsto Tᵢ atTop (𝓝 T)) (times₂ : Tendsto Sᵢ atTop (𝓝 S))
    (first : ClassicalLimit ax aux m data W T V) (second : ClassicalLimit ax aux m data' Y S U)
    (path₁ : SingularPath ax V s₁ T ε₁ m₁ M₁ B₁ L₁)
    (path₂ : SingularPath ax U s₂ S ε₂ m₂ M₂ B₂ L₂)
    (hs₁ : 0 < s₁) (hsT : s₁ < T) (hs₂ : 0 < s₂) (hsS : s₂ < S) :
    T = S ∧ ∀ x, θ x ∈ Ico 0 T → V x = U x := by
  have same := shared_prefix app₁ app₂ stable compact safe hc smooth₁ smooth₂
    initial times₁ times₂ first second
  rcases lt_trichotomy T S with lt|eq|gt
  · rw [min_eq_left lt.le] at same
    exact (first.conflict second lt path₁ hsT hs₁ same).elim
  · rw [min_eq_left eq.le] at same
    exact ⟨eq,same⟩
  · rw [min_eq_right gt.le] at same
    exact (second.conflict first gt path₂ hsS hs₂ (fun x hx => (same x hx).symm)).elim

end
end Cusp.StripNorm
