import WholeFamily
import JetLimit
import EquationLimit
import PatchStability

/-!
# Continuous dependence on a short interval

At time u the traces are Cauchy in the physical spatial norm. The
local input gives continuous dependence for a time depending only on
a compact state set and a norm bound. Its conclusions refer to limits
of values and first derivatives separately. Identifying the derivatives
and verifying the differential equation are part of the proof below.

To apply this input at a later slice we need the same norm bound on all
preceding slices. Such a bound follows from the distance to the individual
terminal times. The size of the time step is allowed to tend to zero as
we take the desired end time closer to the limiting terminal time.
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

/-- Local continuous dependence for smooth representatives in a fixed
state set. On the enlarged slab the sequence has a uniform spatial
norm bound, which may depend on the slab. -/
def LocalStability (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (Ω : Set E) : Prop :=
  ∀ H : Set E, IsCompact H → H ⊆ Ω → ∀ C : ℝ, 0 ≤ C →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : ℝ, 0 ≤ u → v ∈ Icc u (u+ρ) →
    ∀ W : ℕ → D → E, (∀ i j, Function.Periodic (W i) (ax.period j)) →
    (∃ h : ℝ, 0 < h ∧ ∃ M : ℝ, ∀ᶠ i in atTop, ∀ x, θ x ∈ Icc (max 0 (u-h)) (v+h) →
      ContDiffAt ℝ ∞ (W i) x ∧ aux.Physical (W i) x ∧
      SliceBound ax m base H (W i) (θ x) M) →
    (∀ᶠ i in atTop, SliceBound ax m base H (W i) u C) →
    SliceCauchy ax m W u →
    SliceCauchy ax m W v ∧
    (∀ x, θ x = v → LocalValues θ W x) ∧
    (0 < v → ∀ x, θ x = v → LocalJets W x)

theorem Approximation.converges (app : Approximation ax aux m base H c Tᵢ fᵢ W)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (times : ∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i)
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0) :
    ∀ v ∈ Ico 0 T, SliceCauchy ax m W v ∧
      (∀ x, θ x = v → LocalValues θ W x) ∧
      (0 < v → ∀ x, θ x = v → LocalJets W x) := by
  have init := initial.trace app.trace (fun i _ _ => (smooth i).contDiffAt)
    (fun i x hx => app.smooth i x (by rw [hx]; exact ⟨le_rfl,app.pos i⟩))
  let Q (v : ℝ) := (∀ x, θ x = v → LocalValues θ W x) ∧
    (0 < v → ∀ x, θ x = v → LocalJets W x)
  let P (v : ℝ) := v < T → SliceCauchy ax m W v
  have all : ∀ v ∈ Ico 0 T, P v ∧ (v < T → Q v) := by
    apply Reg.propagate_below times hc P (fun v => v < T → Q v)
      (fun i v C => SliceBound ax m base H (W i) v C) app.bound (fun _ => init)
    intro C
    obtain ⟨ρ,hρ,step⟩ := stable H compact safe (max C 0) (le_max_right _ _)
    refine ⟨ρ,hρ,?_⟩
    intro u hu current cauchy v hv _
    have next (ht : v < T) : SliceCauchy ax m W v ∧ Q v := by
      refine step u v hu.1 hv W app.per ?_ ?_ (cauchy hu.2)
      · let h := (T-v)/3
        have pos : 0 < h := div_pos (sub_pos.mpr ht) (by norm_num)
        have gap : v+2*h < T := by unfold h; linarith only [ht]
        obtain ⟨M,bounded⟩ := app.bound (c*h) (mul_pos hc pos)
        refine ⟨h,pos,M,?_⟩
        filter_upwards [times _ gap] with i hi
        intro x hx
        have dist : h ≤ Tᵢ i-θ x := by linarith only [hi,hx.2]
        have here : θ x ∈ Ico 0 (Tᵢ i) :=
          ⟨(le_max_left _ _).trans hx.1,sub_pos.mp (pos.trans_le dist)⟩
        exact ⟨app.smooth i x here,app.phys i x here,
          bounded i (θ x) here (mul_le_mul_of_nonneg_left dist hc.le)⟩
      · filter_upwards [current] with i hi
        exact ⟨hi.1,hi.2.1,hi.2.2.trans (le_max_left _ _)⟩
    exact ⟨fun ht => (next ht).1,fun ht => (next ht).2⟩
  intro v hv
  exact ⟨(all v hv).1 hv.2,(all v hv).2 hv.2⟩

/-- A solution specified by its pointwise representative and its
approximating Cauchy traces on the entire open lifespan. -/
structure LimitSolution (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (data : D → E) (W : ℕ → D → E)
    (T : ℝ) (V : D → E) : Prop where
  trace : ∀ x, θ x = 0 → V x = data x
  per : ∀ i, Function.Periodic V (ax.period i)
  continuous : ∀ x, θ x ∈ Ico 0 T → ContinuousWithinAt V {y | 0 ≤ θ y} x
  regular : ∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x
  phys : ∀ x, θ x ∈ Ioo 0 T → aux.Physical V x
  strong : ∀ v ∈ Ico 0 T, SliceCauchy ax m W v
  values : ∀ x, θ x ∈ Ico 0 T → Tendsto (fun i => W i x) atTop (𝓝 (V x))
  jets : ∀ x, θ x ∈ Ioo 0 T → ∀ p : ℕ → D, Tendsto p atTop (𝓝 x) → ∀ d : D,
    Tendsto (fun i => fderiv ℝ (W i) (p i) d) atTop (𝓝 (fderiv ℝ V x d))

set_option maxHeartbeats 1900000 in
theorem Approximation.prefix_solution (app : Approximation ax aux m base H c Tᵢ fᵢ W)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (hT : 0 < T) (times : ∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i)
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x))) :
    LimitSolution ax aux m data W T (limitField W) := by
  have all := app.converges stable compact safe hc times smooth initial
  have live (x) (hx : θ x ∈ Ico 0 T) : ∀ᶠ i in atTop, θ x ∈ Ico 0 (Tᵢ i) :=
    (times _ hx.2).mono fun _ hi => ⟨hx.1,hi⟩
  have values (x) (hx : θ x ∈ Ico 0 T) :=
    ((all _ hx).2.1 x rfl).regular hx.1
      ((live x hx).mono fun i hi => (app.smooth i x hi).continuousAt)
  have jets (x) (hx : θ x ∈ Ioo 0 T) :=
    ((all _ ⟨hx.1.le,hx.2⟩).2.2 hx.1 x rfl).regular
  refine ⟨?_,?_,fun x hx => (values x hx).1,fun x hx => (jets x hx).1,?_,
    fun v hv => (all v hv).1,fun x hx => (values x hx).2,fun x hx => (jets x hx).2.2⟩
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

theorem Approximation.solution (app : Approximation ax aux m base H c Tᵢ fᵢ W)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (hT : 0 < T) (times : Tendsto Tᵢ atTop (𝓝 T))
    (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x))) :
    LimitSolution ax aux m data W T (limitField W) := by
  exact app.prefix_solution stable compact safe hc hT (fun _ hr =>
    times.eventually (lt_mem_nhds hr)) smooth initial trace

end
end Cusp.StripNorm
