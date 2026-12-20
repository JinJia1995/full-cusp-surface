import JetUniqueness
import Representative
import InitialCompletion

/-!
# Uniqueness for a prescribed family of initial derivatives

Two approximations need not be given the same pointwise initial
representative. Equality of the initial values in L² determines the limits of the
spatial derivatives. This gives the finite-cell Cauchy estimate for the
interleaved sequence. The initial embedding then gives the estimate on
the physical cylinder. Continuity of the local solution map identifies
the two solutions as far as the earlier terminal time.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}


variable {R L P D₀ ν c T T' : ℝ} {k N : ℕ}
  {ax : Axes e t a y θ l lo up R} {m : Measure (ℝ × Icc lo up)}
  {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {base V V' : D → E} {H Ω : Set E}

def JetDevelopment (ax : Axes e t a y θ l lo up R)
    (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (H : Set E) (c P D₀ : ℝ)
    (J : List κ → Lp E 2 (Cell.cellVolume pre.lo pre.up)) (T : ℝ) (V : D → E) : Prop :=
  ∃ (u : ℕ → D → E) (sm : ∀ i, ContDiff ℝ ∞ (u i)),
    (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → u i x = base x) ∧
    (∀ i j, Function.Periodic (u i) (ax.period j)) ∧
    (∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
      Reg.smoothJet e pre.lo pre.up (Axes.origin e t) ax.L 0 (u i) (sm i) β) atTop (𝓝 (J β))) ∧
    ∃ (Tᵢ : ℕ → ℝ) (Y : ℕ → D → E), Tendsto Tᵢ atTop (𝓝 T) ∧
      Approximation ax aux m base H c Tᵢ u Y ∧ LimitSolution ax aux m (limitField u) Y T V ∧
      ∃ s ε m₀ M₀ B Lp : ℝ, 0 < s ∧ s < T ∧ SingularPath ax V s T ε m₀ M₀ B Lp

theorem LimitSolution.stays {Tᵢ : ℕ → ℝ} {Y u : ℕ → D → E} {data : D → E}
    (sol : LimitSolution ax aux m data Y T V)
    (app : Approximation ax aux m base H c Tᵢ u Y)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (compact : IsCompact H) (hc : 0 < c) (lim : Tendsto Tᵢ atTop (𝓝 T)) :
    ∀ x, θ x ∈ Ico 0 T → V x ∈ H := by
  intro x hx
  refine compact.isClosed.mem_of_tendsto (sol.values x hx) ?_
  filter_upwards [lim.eventually (lt_mem_nhds hx.2)] with i hi
  obtain ⟨_,bound⟩ := app.bound _ (mul_pos hc (sub_pos.mpr hi))
  obtain ⟨z,Δ,eq,per,_⟩ := ax.cylinder_pair span (app.per i) (app.per i) x
  have inside := (bound i _ ⟨hx.1,hi⟩ le_rfl).1 z
  rw [eq,per _]
  exact inside

variable [Fintype ι] [FiniteDimensional ℝ E] [CompleteSpace E] [IsLocallyFiniteMeasure m]

set_option maxHeartbeats 3800000 in
theorem JetDevelopment.unique {J J' : List κ → Lp E 2 (Cell.cellVolume pre.lo pre.up)}
    (geo : Reg.Geometry ax pre b A ν)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (left : pre.lo ax.k < P-D₀) (right : P+D₀ < pre.up ax.k)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (same : J [] = J' [])
    (first : JetDevelopment ax pre aux m base H c P D₀ J T V)
    (second : JetDevelopment ax pre aux m base H c P D₀ J' T' V') :
    T = T' ∧ ∀ x, θ x ∈ Ico 0 T → V x = V' x := by
  obtain ⟨u,hu,out,pu,ju,_,_,lim,app,sol,_,_,_,_,_,_,hs,ht,path⟩ := first
  obtain ⟨v,hv,out',pv,jv,_,_,lim',app',sol',_,_,_,_,_,_,hs',ht',path'⟩ := second
  have one : SupportedJets ax N pre.lo pre.up P D₀ base J := ⟨u,hu,out,pu,ju⟩
  have two : SupportedJets ax N pre.lo pre.up P D₀ base J' := ⟨v,hv,out',pv,jv⟩
  have agree := one.determined two (fun i => (pre.chart.widths i).le) same
  have sm (i) : ContDiff ℝ ∞ (interleave u v i) := by
    unfold interleave
    split
    · exact hu _
    · exact hv _
  have periodic (i j) : Function.Periodic (interleave u v i) (ax.period j) := by
    unfold interleave
    split
    · exact pu _ _
    · exact pv _ _
  have exterior (i x) (hx : θ x = 0) (far : D₀ ≤ |l x-P|) : interleave u v i x = base x := by
    unfold interleave
    split
    · exact out _ x hx far
    · exact out' _ x hx far
  have together := Reg.mass_interleave_of_jets e t N pre.lo pre.up
    (Axes.origin e t) ax.L 0 u hu v hv J ju (fun β hβ => by rw [agree β hβ]; exact jv β hβ)
  obtain ⟨initial,_⟩ := geo.initial_completion widths left right hN m sm periodic exterior together
  exact app.representative app' stable compact safe hc hu hv initial lim lim' sol sol' path path'
    hs ht hs' ht'

end
end Cusp.StripNorm
