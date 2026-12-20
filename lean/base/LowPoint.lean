import Embedding

/-!
# Low order pointwise bounds before time integration

For a word γ of length less than 7 sob(d), append one time derivative
and the spatial derivatives used by the embedding. The resulting words
have length at most 8 sob(d), so their derivative weights equal one.
For the fields measured with density J, removing this density costs
exactly one factor μ^(-1/2) in the estimate.
-/

namespace Cusp.Embedding

open MeasureTheory Weights Exchange Slice
open scoped ContDiff

variable {T Ω ι D E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial embedding on the slice, including the low orders. Neither
the energy inequality nor any pointwise bound on low derivatives is
part of this assumption. -/
structure Spatial (m : Measure Ω) (d N : ℕ) (t : ι) (e : ι → D)
    (X : T → Ω → D) (u : T → D → E) (B : Finset (List ι)) (C : ℝ) : Prop where
  embedding_nonneg : 0 ≤ C
  spatial : ∀ β ∈ B, t ∉ β
  order : ∀ β ∈ B, β.length ≤ sob d
  embedding : ∀ α : List ι, α.length + sob d ≤ N → ∀ s z,
    ‖Chain.mixed e α (u s) (X s z)‖ ≤
      C * ∑ β ∈ B, size m 1 (fun y => Chain.mixed e β (Chain.mixed e α (u s)) (X s y))

namespace Spatial

variable {m : Measure Ω} {d N : ℕ} {t : ι} {e : ι → D} {X : T → Ω → D}
  {u : T → D → E} {B : Finset (List ι)} {C : ℝ} (h : Spatial m d N t e X u B C)

include h

/-- Sum a common square integral bound over the spatial suffixes. -/
theorem time_sum (hN : 8 * sob d ≤ N) (γ : List ι) (hγ : γ.length < 7 * sob d)
    (s : T) (z : Ω) {R : ℝ} (hr : ∀ β ∈ B,
      size m 1 (fun y => Chain.mixed e β (Chain.mixed e (γ ++ [t]) (u s)) (X s y)) ≤ R) :
    ‖Chain.mixed e (γ ++ [t]) (u s) (X s z)‖ ≤ C * B.card * R := by
  have hn : (γ ++ [t]).length + sob d ≤ N := by
    rw [List.length_append, List.length_singleton]
    omega
  have hb := Finset.sum_le_sum hr
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  rw [mul_assoc]
  exact (h.embedding _ hn s z).trans (mul_le_mul_of_nonneg_left hb h.embedding_nonneg)

variable [TopologicalSpace Ω] [DecidableEq ι] {P : Family T Ω}

/-- Each spatial suffix preserves the time count. Even when γ itself
contains time derivatives, the full derivative weight is one. -/
theorem time_suffix (hN : 8 * sob d ≤ N) {J : T → Ω → ℝ}
    (hen : ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        size m (J s) (fun z => Chain.mixed e α (u s) (X s z)) ≤ P.F s)
    (γ : List ι) (hγ : γ.length < 7 * sob d) (s : T) (β : List ι) (hβ : β ∈ B) :
    size m (J s) (fun y => Chain.mixed e β (Chain.mixed e (γ ++ [t]) (u s)) (X s y)) ≤
      P.F s := by
  have hn : (γ ++ [t] ++ β).length ≤ 8 * sob d := by
    rw [List.length_append, List.length_append, List.length_singleton]
    have := h.order β hβ
    omega
  have hc : (γ ++ [t]).count t ≤ (γ ++ [t] ++ β).length := by
    rw [List.length_append]
    exact List.count_le_length.trans (Nat.le_add_right _ _)
  have hr : ((γ ++ [t] ++ β).length : ℝ) ≤ s₀ d := by
    unfold s₀
    exact_mod_cast hn
  have hv := hen _ (hn.trans hN) s
  rw [List.count_append, List.count_eq_zero_of_not_mem (h.spatial β hβ), Nat.add_zero,
    Slice.weight, weight_one _ (Nat.cast_le.mpr hc) hr, one_mul, mixed_append] at hv
  exact hv

/-- For fields with ordinary square integrals no factor of μ occurs. -/
theorem time_unweighted (hN : 8 * sob d ≤ N)
    (hen : ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        size m 1 (fun z => Chain.mixed e α (u s) (X s z)) ≤ P.F s)
    (γ : List ι) (hγ : γ.length < 7 * sob d) (s : T) (z : Ω) :
    ‖Chain.mixed e (γ ++ [t]) (u s) (X s z)‖ ≤ C * B.card * P.F s :=
  h.time_sum hN γ hγ s z (h.time_suffix (P := P) (J := fun _ => 1) hN hen γ hγ s)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/-- The lower bound for J is used only after applying all derivatives.
In particular no derivative falls on the square root of J. -/
theorem time_weighted (hN : 8 * sob d ≤ N) (hX : ∀ s, Continuous (X s))
    (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (hen : ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        size m (P.J s) (fun z => Chain.mixed e α (u s) (X s z)) ≤ P.F s)
    (γ : List ι) (hγ : γ.length < 7 * sob d) (s : T) (z : Ω) :
    ‖Chain.mixed e (γ ++ [t]) (u s) (X s z)‖ ≤ C * B.card * P.μ s ^ (-1/2 : ℝ) * P.F s := by
  rw [mul_assoc (C * B.card)]
  apply h.time_sum hN γ hγ s z
  intro β hβ
  have hb := h.time_suffix (P := P) (J := P.J) hN hen γ hγ s β hβ
  have hc := ((mixed_smooth e β (mixed_smooth e (γ ++ [t]) (hu s))).continuous.comp (hX s)).norm
  have hl := (Product.remove_density (P.pos s) (Filter.Eventually.of_forall (P.lo s))
    hc.aemeasurable (int_sq m (P.cont s) hc)).2
  simp only [Function.comp_apply, size, norm_norm] at hl
  rw [neg_div]
  exact hl.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos (P.pos s) _).le)

end Spatial
end Cusp.Embedding
