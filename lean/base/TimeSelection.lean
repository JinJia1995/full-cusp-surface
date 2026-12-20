import PathLimit
import LocalStability

/-!
# Uniqueness of the limiting lifespan

If two limiting solutions agree on their common interval, the longer
one would give a local C¹ extension through the contact point of the
shorter one. Once this rules out two distinct subsequential limits,
compactness gives convergence of the full sequence of lifespans.
-/
namespace Cusp.StripNorm
open Set Filter SimpleWave Strip MeasureTheory
open scoped Topology

theorem time_selection {u v : ℝ} {t : ℕ → ℝ} (compact : ∀ i, t i ∈ Icc u v)
    (rigid : ∀ φ ψ : ℕ → ℕ, StrictMono φ → StrictMono ψ → ∀ T S : ℝ,
      Tendsto (t ∘ φ) atTop (𝓝 T) → Tendsto (t ∘ ψ) atTop (𝓝 S) → T < S → False) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T : ℝ, Tendsto (t ∘ φ) atTop (𝓝 T) →
      Tendsto t atTop (𝓝 T) := by
  intro φ hφ T lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra bad
  let K := Icc u v ∩ (Metric.ball T ε)ᶜ
  have closed : IsCompact K := isCompact_Icc.inter_right Metric.isOpen_ball.isClosed_compl
  have often : ∃ᶠ i in atTop, t i ∈ K :=
    (not_eventually.mp bad).mono fun i hi => ⟨compact i,hi⟩
  obtain ⟨S,hS,ψ,hψ,lim'⟩ := closed.tendsto_subseq' often
  rcases lt_trichotomy T S with before | same | after
  · exact rigid φ ψ hφ hψ T S lim lim' before
  · subst S
    exact hS.2 (Metric.mem_ball_self hε)
  · exact rigid ψ φ hψ hφ S T lim' lim after

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {data V W : D → E} {Vᵢ Wᵢ : ℕ → D → E}
  {s T S ε m₀ M₀ B Lp : ℝ}

theorem LimitSolution.conflict {data' : D → E} (_first : LimitSolution ax aux m data Vᵢ T V)
    (second : LimitSolution ax aux m data' Wᵢ S W) (hTS : T < S)
    (path : SingularPath ax V s T ε m₀ M₀ B Lp) (hsT : s < T) (hs : 0 < s)
    (same : ∀ x, θ x ∈ Ico 0 T → V x = W x) : False := by
  obtain ⟨z,p,_,no⟩ := path.no_extension hsT
  have inside : θ (ax.labelLine T z p) ∈ Ioo 0 S := by
    rw [(ax.labelLine_coord T z p).1]
    exact ⟨hs.trans hsT,hTS⟩
  apply no W (second.regular _ inside)
  exact Eventually.of_forall fun x hx => (same x ⟨hs.le.trans hx.1.le,hx.2⟩).symm

end Cusp.StripNorm
