import SliceTrace
import EarlyEnergy

/-!
# Physical bounds on the whole interval

Up to the entrance the spatial mass on the first cell and the far
field comparison give a single uniform bound. After the entrance the
bound depends on the distance to the individual lifespans. Taking the
larger of the two bounds allows us to use the same Cauchy norm across
the entrance.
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

structure Approximation (ax : Axes e t a y θ l lo up R)
    (aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (H : Set E) (c : ℝ)
    (Tᵢ : ℕ → ℝ) (fᵢ W : ℕ → D → E) : Prop where
  pos : ∀ i, 0 < Tᵢ i
  trace : ∀ i x, θ x = 0 → W i x = fᵢ i x
  per : ∀ i j, Function.Periodic (W i) (ax.period j)
  smooth : ∀ i x, θ x ∈ Ico 0 (Tᵢ i) → ContDiffAt ℝ ∞ (W i) x
  phys : ∀ i x, θ x ∈ Ico 0 (Tᵢ i) → aux.Physical (W i) x
  bound : ∀ j : ℝ, 0 < j → ∃ C : ℝ, ∀ i, ∀ v ∈ Ico 0 (Tᵢ i),
    j ≤ c*(Tᵢ i-v) → SliceBound ax m base H (W i) v C

theorem Approximation.comp (app : Approximation ax aux m base H c Tᵢ fᵢ W) (φ : ℕ → ℕ) :
    Approximation ax aux m base H c (Tᵢ ∘ φ) (fᵢ ∘ φ) (W ∘ φ) := by
  refine ⟨fun i => app.pos (φ i),fun i => app.trace (φ i),fun i => app.per (φ i),
    fun i => app.smooth (φ i),fun i => app.phys (φ i),?_⟩
  intro j hj
  obtain ⟨C,est⟩ := app.bound j hj
  exact ⟨C,fun i => est (φ i)⟩

variable [Fintype ι] {b : Symbols ι E} {A : E → E →L[ℝ] E}

set_option maxHeartbeats 2600000 in
theorem whole_family {U F : ℕ → D → E}
    (seg : ∀ i, Reg.Segment ax pre (fᵢ i) s (U i))
    (ev : ∀ i, Reg.Evolution ax aux b A Ω s (Tᵢ i) r (U i) (F i))
    (eqns : pre.dir = aux.dir) (eqC : pre.C = aux.C)
    (sub : pre.sys.W ⊆ Ω) (inside : Ω ⊆ aux.sys.W)
    (paths : ∀ i, ContactPath ax (F i) s (Tᵢ i) ε m₀ M₀ B Lp)
    {B₁ : ℝ} (first : ∀ i, ∀ v ∈ Icc 0 s, SliceBound ax m base pre.sys.W (U i) v B₁)
    {budget : ℝ → ℝ} (last : ∀ i, ∀ j : ℝ, 0 < j → ∀ v ∈ Ico s (Tᵢ i),
      j ≤ c*(Tᵢ i-v) → SliceBound ax m base H (F i) v (budget j)) :
    let W := fun i => Reg.full θ s (U i) (F i)
    Approximation ax aux m base (pre.sys.W ∪ H) c Tᵢ fᵢ W ∧
      ∀ i, ContactPath ax (W i) s (Tᵢ i) ε m₀ M₀ B Lp := by
  intro W
  have joined (i) := (ev i).joined (seg i) eqns eqC sub inside
  have after (i x) (hx : θ x ∈ Ico s (Tᵢ i)) : W i =ᶠ[𝓝 x] F i :=
    (joined i).2.2.2.2.2 x ⟨(ev i).start.trans_le hx.1,hx.2⟩
  refine ⟨⟨fun i => (ev i).start.trans (ev i).positive,fun i => (joined i).1,
    fun i => (joined i).2.1,fun i x hx => (joined i).2.2.1 x hx.2,
    fun i => (joined i).2.2.2.1,?_⟩,?_⟩
  · intro j hj
    refine ⟨max B₁ (budget j),?_⟩
    intro i v hv gap
    rcases le_total v s with h | h
    · have est := ((first i v ⟨hv.1,h⟩).mono (subset_union_left (t := H))).germ (W := W i)
        (fun x hx => (joined i).2.2.2.2.1 x (hx.trans_le h))
      exact ⟨est.1,est.2.1,est.2.2.trans (le_max_left _ _)⟩
    · have est := ((last i j hj v ⟨h,hv.2⟩ gap).mono (subset_union_right (s := pre.sys.W))).germ
        (W := W i) (fun x hx => after i x (by rw [hx]; exact ⟨h,hv.2⟩))
      exact ⟨est.1,est.2.1,est.2.2.trans (le_max_right _ _)⟩
  · intro i
    obtain ⟨z,X,bounded,lip,grad⟩ := paths i
    refine ⟨z,X,bounded,lip,?_⟩
    intro v hv x hx
    have eq := after i (ax.labelLine v z x) (by rwa [(ax.labelLine_coord v z x).1])
    dsimp only
    rw [Reg.directional_germ e a eq]
    exact grad v hv x hx

end
end Cusp.StripNorm
