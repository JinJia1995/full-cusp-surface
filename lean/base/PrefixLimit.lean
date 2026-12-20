import WholeFamily
import JetLimit
import EquationLimit

/-!
# Classical limits on closed time intervals below the terminal time

A smooth past for each approximation allows us to work on a neighborhood
of the initial slice. We use the spatial Cauchy condition only there.
On later slices local convergence of values and first derivatives
suffices to pass to the equation.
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

structure PastApproximation (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (H : Set E) (c : ℝ)
    (Tᵢ : ℕ → ℝ) (fᵢ W : ℕ → D → E) : Prop
    extends Approximation ax aux m base H c Tᵢ fᵢ W where
  past : ∀ i x, θ x < Tᵢ i → ContDiffAt ℝ ∞ (W i) x

theorem PastApproximation.comp (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (φ : ℕ → ℕ) : PastApproximation ax aux m base H c (Tᵢ ∘ φ) (fᵢ ∘ φ) (W ∘ φ) :=
  ⟨app.toApproximation.comp φ, fun i => app.past (φ i)⟩

/-- We require local convergence on each prefix only for sequences with
the bounds and smooth extensions provided by the joined solutions. -/
def PrefixConvergence (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (Ω : Set E) : Prop :=
  ∀ H : Set E, IsCompact H → H ⊆ Ω →
  ∀ {c : ℝ} {Tᵢ : ℕ → ℝ} {fᵢ W : ℕ → D → E} {T : ℝ},
    PastApproximation ax aux m base H c Tᵢ fᵢ W → 0 < c →
    (∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i) → SliceCauchy ax m W 0 →
    ∀ v ∈ Ico 0 T, (∀ x, θ x = v → LocalValues θ W x) ∧
      (0 < v → ∀ x, θ x = v → LocalJets W x)

/-- The initial traces are Cauchy in the spatial norm. Interior derivatives
are identified by testing along every convergent sequence of points. -/
structure ClassicalLimit (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (data : D → E) (W : ℕ → D → E)
    (T : ℝ) (V : D → E) : Prop where
  trace : ∀ x, θ x = 0 → V x = data x
  per : ∀ i, Function.Periodic V (ax.period i)
  continuous : ∀ x, θ x ∈ Ico 0 T → ContinuousWithinAt V {y | 0 ≤ θ y} x
  regular : ∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x
  phys : ∀ x, θ x ∈ Ioo 0 T → aux.Physical V x
  initial : SliceCauchy ax m W 0
  values : ∀ x, θ x ∈ Ico 0 T → Tendsto (fun i => W i x) atTop (𝓝 (V x))
  jets : ∀ x, θ x ∈ Ioo 0 T → ∀ p : ℕ → D, Tendsto p atTop (𝓝 x) → ∀ d : D,
    Tendsto (fun i => fderiv ℝ (W i) (p i) d) atTop (𝓝 (fderiv ℝ V x d))

theorem PastApproximation.converges (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (times : ∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i)
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0) :
    ∀ v ∈ Ico 0 T, (∀ x, θ x = v → LocalValues θ W x) ∧
      (0 < v → ∀ x, θ x = v → LocalJets W x) := by
  have init := initial.trace app.trace (fun i _ _ => (smooth i).contDiffAt)
    (fun i x hx => app.smooth i x (by rw [hx]; exact ⟨le_rfl,app.pos i⟩))
  exact stable H compact safe app hc times init

set_option maxHeartbeats 1900000 in
theorem PastApproximation.prefix_solution (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (hT : 0 < T) (times : ∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i)
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x))) :
    ClassicalLimit ax aux m data W T (limitField W) := by
  have all := app.converges stable compact safe hc times smooth initial
  have live (x) (hx : θ x ∈ Ico 0 T) : ∀ᶠ i in atTop, θ x ∈ Ico 0 (Tᵢ i) :=
    (times _ hx.2).mono fun _ hi => ⟨hx.1,hi⟩
  have values (x) (hx : θ x ∈ Ico 0 T) :=
    ((all _ hx).1 x rfl).regular hx.1
      ((live x hx).mono fun i hi => (app.smooth i x hi).continuousAt)
  have jets (x) (hx : θ x ∈ Ioo 0 T) :=
    ((all _ ⟨hx.1.le,hx.2⟩).2 hx.1 x rfl).regular
  refine ⟨?_,?_,fun x hx => (values x hx).1,fun x hx => (jets x hx).1,?_,
    ?_,fun x hx => (values x hx).2,fun x hx => (jets x hx).2.2⟩
  · intro x hx
    have hx' : θ x ∈ Ico 0 T := by rw [hx]; exact ⟨le_rfl,hT⟩
    exact tendsto_nhds_unique_of_eventuallyEq (values x hx').2 (trace x hx)
      (Eventually.of_forall (fun i => app.trace i x hx))
  · intro j x
    have eq : (fun i => W i (x+ax.period j)) = (fun i => W i x) :=
      funext fun i => app.per i j x
    simp only [limitField,eq]
  · intro x hx
    have near : ∀ᶠ y in 𝓝 x, θ y ∈ Ioo 0 T :=
      (θ.continuous.tendsto x).eventually (Ioo_mem_nhds hx.1 hx.2)
    apply aux.physical_limit (U := W)
    · filter_upwards [near] with y hy
      exact (live y ⟨hy.1.le,hy.2⟩).mono fun i hi => app.phys i y hi
    · exact near.mono fun y hy => (jets y hy).2.1
    · filter_upwards [near] with y hy
      intro j
      exact (jets y hy).2.2 _ tendsto_const_nhds (e j)
  · exact initial.trace app.trace (fun i _ _ => (smooth i).contDiffAt)
      (fun i x hx => app.smooth i x (by rw [hx]; exact ⟨le_rfl,app.pos i⟩))

theorem PastApproximation.solution (app : PastApproximation ax aux m base H c Tᵢ fᵢ W)
    (stable : PrefixConvergence ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (hT : 0 < T) (times : Tendsto Tᵢ atTop (𝓝 T))
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x))) :
    ClassicalLimit ax aux m data W T (limitField W) := by
  exact app.prefix_solution stable compact safe hc hT (fun _ hr =>
    times.eventually (lt_mem_nhds hr)) smooth initial trace

variable [Fintype ι] {b : Symbols ι E} {A : E → E →L[ℝ] E}

set_option maxHeartbeats 2600000 in
theorem past_family {U F : ℕ → D → E}
    (seg : ∀ i, Reg.Segment ax pre (fᵢ i) s (U i))
    (ev : ∀ i, Reg.Evolution ax aux b A Ω s (Tᵢ i) r (U i) (F i))
    (eqns : pre.dir = aux.dir) (eqC : pre.C = aux.C)
    (sub : pre.sys.W ⊆ Ω) (inside : Ω ⊆ aux.sys.W)
    (paths : ∀ i, ContactPath ax (F i) s (Tᵢ i) ε m₀ M₀ B Lp)
    {B₁ : ℝ} (first : ∀ i, ∀ v ∈ Icc 0 s, SliceBound ax m base pre.sys.W (U i) v B₁)
    {budget : ℝ → ℝ} (last : ∀ i, ∀ j : ℝ, 0 < j → ∀ v ∈ Ico s (Tᵢ i),
      j ≤ c*(Tᵢ i-v) → SliceBound ax m base H (F i) v (budget j)) :
    let W := fun i => Reg.full θ s (U i) (F i)
    PastApproximation ax aux m base (pre.sys.W ∪ H) c Tᵢ fᵢ W ∧
      ∀ i, ContactPath ax (W i) s (Tᵢ i) ε m₀ M₀ B Lp := by
  obtain ⟨app,contact⟩ := whole_family seg ev eqns eqC sub inside paths first last
  exact ⟨⟨app,fun i => ((ev i).joined (seg i) eqns eqC sub inside).2.2.1⟩,contact⟩

end
end Cusp.StripNorm
