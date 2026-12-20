import NormalBound
import VectorRecovery

/-!
# One constant for all choices of the removed direction

The sum is over words of length N and members of those words. At this
last step the dimension affects the constant alone. The time count
in the weight is still the time count of the original word.
-/
namespace Cusp.NormalRows
open Column Normal Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory Slice Weights
variable {D T Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [DecidableEq κ] {μ : Measure Ω} [IsFiniteMeasure μ] {P : Family T Ω}
  {d N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : T → Ω → D} {u v : T → D → Q ι E} {K U : Set (Q ι E)}
  {C : ℝ} {α : List κ}
  [Fintype κ] {b : Symbols ι E} {Φ : T → D → ℝ}

theorem uniform_removed {k : Type*} [Fintype k] {l : ℕ} {V : List k → k → T → ℝ}
    {g : T → ℝ} (hg : ∀ s, 0 ≤ g s)
    (h : ∀ α : List k, α.length = l → ∀ i ∈ α, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, V α i s ≤ B * g s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List k, α.length = l → ∀ i ∈ α, ∀ s, V α i s ≤ B * g s := by
  classical
  have hv (α : List k) (i : k) :
      ∃ B : ℝ, 0 ≤ B ∧ (α.length = l → i ∈ α → ∀ s, V α i s ≤ B * g s) := by
    by_cases hn : α.length = l
    · by_cases hi : i ∈ α
      · obtain ⟨B,hB,he⟩ := h α hn i hi
        exact ⟨B,hB,fun _ _ => he⟩
      · exact ⟨0,le_rfl,fun _ hh => (hi hh).elim⟩
    · exact ⟨0,le_rfl,fun hh => (hn hh).elim⟩
  choose c hc he using hv
  let R := fun w : Composition.Words k l × k => c (Chain.unpack w.1.2) w.2
  have hR (w) : 0 ≤ R w := hc _ _
  refine ⟨∑ w, R w, Finset.sum_nonneg (fun w _ => hR w), ?_⟩
  intro α hn i hi s
  let w : Composition.Words k l × k :=
    (⟨⟨α.length, Nat.lt_succ_of_le hn.le⟩, Chain.slots α⟩, i)
  have hw : R w = c α i := congrArg (fun r => c r i) (Chain.unpack_slots α)
  refine (he α i hn hi s).trans (mul_le_mul_of_nonneg_right ?_ (hg s))
  rw [← hw]
  exact Finset.single_le_sum (f := R) (fun z _ => hR z) (Finset.mem_univ w)

omit [DecidableEq ι] in
theorem uniform_vector (h : Composition.Data μ P d N e t X u v K C)
    (hr : ∀ α : List κ, α.length = N → ∀ L : State ι E →L[ℝ] ℝ,
      Composition.Recovered μ P d e t a X u v α (L.comp (H ι E))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ i ∈ α, ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size μ 1 (fun z => H ι E (Chain.mixed e (Exchange.shift i a α)
          (u s - v s) (X s z))) ≤ B * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  let V := fun (α : List κ) (i : κ) (s : T) =>
    Slice.weight P d N (α.count t) s *
      Exchange.size μ 1 (fun z => H ι E (Chain.mixed e (Exchange.shift i a α)
        (u s - v s) (X s z)))
  have hpos (s : T) : 0 ≤ P.μ s ^ (-3/10 : ℝ) * P.F s :=
    mul_nonneg (Real.rpow_pos_of_pos (P.pos s) _).le (P.nonneg s)
  have hu (α : List κ) (hn : α.length = N) (i : κ) (hi : i ∈ α) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s, V α i s ≤ B * (P.μ s ^ (-3/10 : ℝ) * P.F s) := by
    obtain ⟨B,hB,he⟩ := vector_estimate h (hr α hn) i hi
    refine ⟨B,hB,fun s => ?_⟩
    specialize he s
    rw [hn, mul_assoc B] at he
    exact he
  obtain ⟨B,hB,he⟩ := uniform_removed hpos hu
  refine ⟨B,hB,fun α hn i hi s => ?_⟩
  rw [mul_assoc B]
  exact he α hn i hi s

theorem uniform_evolution
    (h : Composition.Data μ P d N e t X u v K C)
    (ho : IsOpen U) (hku : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E))
    (hg : ∀ z ∈ K, Gap (b.coeff z))
    (hr : ∀ s z, ∀ᶠ w in 𝓝 (X s z), FromGraph.Evolution e t a y b (u s) (v s) (Φ s) w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ i ∈ α, ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size μ 1 (fun z => H ι E (Chain.mixed e (Exchange.shift i a α)
          (u s - v s) (X s z))) ≤ B * P.μ s ^ (-3/10 : ℝ) * P.F s :=
  uniform_vector h (fun _ hn L => from_evolution L h ho hku hs hy hJ htop hgeo hg hr hn)

end
end Cusp.NormalRows
