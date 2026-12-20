import NormalEstimate
import Frame

/-!
# Recovering the full state vector

Each fixed scalar functional may have its own estimate. Only the finitely
many coordinate functionals of H = (V,W) are needed. Multiply each by the
corresponding basis vector and sum before passing to the slice norm.
-/

namespace Cusp.NormalRows

open Normal Frame MeasureTheory Slice Chain

variable {ι E T Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {P : Family T Ω}

/-- Combine coordinate controls even when their constants differ. -/
theorem coordinates_control {w : T → ℝ} {g : T → Ω → State ι E}
    (hw : ∀ s, 0 ≤ w s)
    (hg : ∀ k, Control μ P w (fun s z => hcoord ι E k (g s z))) :
    Control μ P w g := by
  have hsum := Control.sum (m := μ) (P := P) Finset.univ
    (fun k s z => hcoord ι E k (g s z) • hvec ι E k) hw (by
      intro k _
      refine (hg k).scale (norm_nonneg (hvec ι E k)) ?_
      intro s z
      rw [norm_smul, mul_comm])
  exact hsum.of_eq fun s z => reconstructH (g s z)

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [DecidableEq κ]
  {d N : ℕ} {e : κ → D} {t a : κ} {X : T → Ω → D} {u v : T → D → Q ι E}
  {K : Set (Q ι E)} {C : ℝ} {α : List κ}

/-- Keep the time count of the original word when replacing i by a. -/
theorem vector_control (h : Composition.Data μ P d N e t X u v K C)
    (hr : ∀ L : State ι E →L[ℝ] ℝ, Composition.Recovered μ P d e t a X u v α
      (L.comp (H ι E))) (i : κ) (hi : i ∈ α) :
    Control μ (Selection.flat P) (Selection.adjusted P d α.length (α.count t) (-3/10))
      (fun s z => H ι E (mixed e (Exchange.shift i a α) (u s - v s) (X s z))) := by
  refine coordinates_control (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le) ?_
  intro k
  refine (hr (hcoord ι E k) i hi).of_eq ?_
  intro s z
  let W := (hcoord ι E k).comp (H ι E)
  have he : (W ∘ u s) - (W ∘ v s) = W ∘ (u s - v s) :=
    funext fun x => (map_sub W (u s x) (v s x)).symm
  rw [he, Composition.mixed_projection e _ (q := u s - v s)
    ((h.state s).sub (h.ref s)) W]
  rfl

theorem vector_estimate (h : Composition.Data μ P d N e t X u v K C)
    (hr : ∀ L : State ι E →L[ℝ] ℝ, Composition.Recovered μ P d e t a X u v α
      (L.comp (H ι E))) (i : κ) (hi : i ∈ α) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d α.length (α.count t) s *
      Exchange.size μ 1 (fun z => H ι E (mixed e (Exchange.shift i a α)
        (u s - v s) (X s z))) ≤ L * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  refine Composition.measured (vector_control h hr i hi) ?_
  intro s
  exact (H ι E).continuous.comp
    ((Composition.smooth e _ ((h.state s).sub (h.ref s))).continuous.comp (h.cont s))

end Cusp.NormalRows
