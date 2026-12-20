import TimeSelection
import TimeRigidity

/-!
# Convergence of the full sequence of lifespans

Two sublimits agree during their common interval by continuous
dependence applied to their interleaving. A strictly later sublimit
would yield a continuously differentiable extension at a point where
the earlier sublimit has unbounded physical derivative. Thus the
lifespans converge even when the contact label is not unique.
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
  {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {base data : D → E} {Ω H : Set E}
  {s T r c δ tstar Δ ε m₀ M₀ B Lp : ℝ} {Tᵢ : ℕ → ℝ} {W fᵢ : ℕ → D → E}
  [Fintype κ] [DecidableEq κ]

theorem LimitSolution.moving (sol : LimitSolution ax aux m data W T base)
    (v : ℝ) (hv : v ∈ Ioo 0 T) (zᵢ : ℕ → Icc lo up) (z : Icc lo up)
    (hz : Tendsto zᵢ atTop (𝓝 z)) (x : ℝ) :
    Tendsto (fun i => directional e a (W i) (ax.labelLine v (zᵢ i) x))
      atTop (𝓝 (directional e a base (ax.labelLine v z x))) := by
  have point : Tendsto (fun i => ax.labelLine v (zᵢ i) x) atTop (𝓝 (ax.labelLine v z x)) :=
    (ax.cylinder_continuous.tendsto (v,x,z)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz))
  exact sol.jets _ (by rwa [(ax.labelLine_coord v z x).1]) _ point (e a)

omit [Fintype κ] [DecidableEq κ] in
theorem SingularPath.transfer {U V : D → E} (path : SingularPath ax U s T ε m₀ M₀ B Lp)
    (hs : 0 < s) (ht : s < T) (same : ∀ x, θ x ∈ Ico 0 T → U x = V x) :
    SingularPath ax V s T ε m₀ M₀ B Lp := by
  obtain ⟨z,X,bounded,lip,est,blow⟩ := path
  have jets (v : ℝ) (hv : v ∈ Ico s T) (x : ℝ) :
      directional e a U (ax.labelLine v z x) = directional e a V (ax.labelLine v z x) := by
    apply Reg.directional_germ
    have time : θ (ax.labelLine v z x) ∈ Ioo 0 T := by
      rw [(ax.labelLine_coord v z x).1]
      exact ⟨hs.trans_le hv.1,hv.2⟩
    filter_upwards [(θ.continuous.tendsto _).eventually (Ioo_mem_nhds time.1 time.2)] with y hy
    exact same y ⟨hy.1.le,hy.2⟩
  refine ⟨z,X,bounded,lip,?_,?_⟩
  · intro v hv x hx
    dsimp only
    rw [← jets v hv x]
    exact est v hv x hx
  · exact blow.congr' (by
      filter_upwards [Ico_mem_nhdsLT ht] with v hv
      rw [jets v hv])

set_option maxHeartbeats 4400000 in
theorem Approximation.physical_limit (app : Approximation ax aux m base H c Tᵢ fᵢ W)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x)))
    (hs : 0 < s) (hδ : 0 < δ) (hε : 0 < ε) (hm : 0 < m₀) (hM : 0 < M₀)
    (interval : ∀ i, Tᵢ i ∈ Icc (s+δ) r) (error : ∀ i, |Tᵢ i-tstar| ≤ Δ)
    (paths : ∀ i, ContactPath ax (W i) s (Tᵢ i) ε m₀ M₀ B Lp) :
    ∃ T V, T ∈ Icc (s+δ) r ∧ |T-tstar| ≤ Δ ∧ Tendsto Tᵢ atTop (𝓝 T) ∧
      LimitSolution ax aux m data W T V ∧ SingularPath ax V s T (ε/2) m₀ M₀ B Lp ∧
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

end
end Cusp.StripNorm
