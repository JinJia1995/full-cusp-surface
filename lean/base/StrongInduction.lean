import StrongInterpolate

/-!
# Uniform convergence of the spatial derivatives through order N

The top mass bounds the L² norm of each derivative through order N+1.
Removing the final letter of a spatial word and then appending it twice
gives two words whose lengths differ by two. Integration by parts bounds
the square of the intermediate norm by the product of their norms.
Thus convergence for the shorter word implies convergence for the middle
one. We perform this induction with one tail of indices for all times,
then add over the finite set of words.
-/
namespace Cusp.Cartesian
open Set SimpleWave
open scoped ContDiff

variable {n : ℕ}

set_option maxHeartbeats 1400000 in
theorem strong_word_sum (b : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (d : ℕ → ℕ → ℝ → List (Index n) → ℝ)
    (nonneg : ∀ i j t α, 0 ≤ d i j t α)
    (step : ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      ∀ α : List (Index n), none ∉ α → ∀ l : Fin (n+1),
        d i j t (α ++ [some l]) ^ 2 ≤ d i j t α * d i j t (α ++ [some l,some l]))
    (top : ∃ G : ℝ, 0 < G ∧ ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      (∑ α ∈ Cell.spatialWords none (N+1), d i j t α ^ 2) ≤ G)
    (low : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      (∑ α ∈ Cell.spatialWords none 1, d i j t α ^ 2) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      (∑ α ∈ Cell.spatialWords none (N-1+1), d i j t α ^ 2) ≤ ε := by
  obtain ⟨G,hG,k₀,bound⟩ := top
  obtain ⟨k₁,interp⟩ := step
  have root := Real.sqrt_pos.mpr hG
  have word (α : List (Index n)) : α.length ≤ N → none ∉ α →
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      d i j t α ^ 2 ≤ ε := by
    induction α using List.reverseRecOn with
    | nil =>
      intro _ _ ε hε
      obtain ⟨k,small⟩ := low ε hε
      refine ⟨k,?_⟩
      intro i hi j hj t ht
      have empty : ([] : List (Index n)) ∈ Cell.spatialWords none 1 :=
        Cell.mem_spatialWords.mpr ⟨by simp,by simp⟩
      exact (Finset.single_le_sum (f := fun β => d i j t β ^ 2)
        (fun _ _ => sq_nonneg _) empty).trans (small i hi j hj t ht)
    | append_singleton α l ih =>
      intro len space ε hε
      rw [List.length_append,List.length_singleton] at len
      rw [List.mem_append,List.mem_singleton] at space
      obtain ⟨hn,hl⟩ := not_or.mp space
      cases l with
      | none => exact (hl rfl).elim
      | some l =>
        have pos := div_pos hε root
        obtain ⟨k₂,small⟩ := ih (by omega) hn _ (sq_pos_of_pos pos)
        refine ⟨max k₀ (max k₁ k₂),?_⟩
        intro i hi j hj t ht
        obtain ⟨i₀,i'⟩ := max_le_iff.mp hi
        obtain ⟨i₁,i₂⟩ := max_le_iff.mp i'
        obtain ⟨j₀,j'⟩ := max_le_iff.mp hj
        obtain ⟨j₁,j₂⟩ := max_le_iff.mp j'
        have high : α ++ [some l,some l] ∈ Cell.spatialWords none (N+1) := by
          refine Cell.mem_spatialWords.mpr ⟨?_,by simp [hn]⟩
          rw [List.length_append]
          change α.length + 2 ≤ N+1
          omega
        have upper : d i j t (α ++ [some l,some l]) ≤ Real.sqrt G :=
          Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun β => d i j t β ^ 2)
            (fun _ _ => sq_nonneg _) high).trans (bound i i₀ j j₀ t ht))
        have lower : d i j t α ≤ ε / Real.sqrt G :=
          le_of_sq_le_sq (small i i₂ j j₂ t ht) pos.le
        exact (interp i i₁ j j₁ t ht α hn l).trans
          ((mul_le_mul lower upper (nonneg _ _ _ _) pos.le).trans_eq
            (div_mul_cancel₀ _ root.ne'))
  have total (S : Finset (List (Index n))) :
      S ⊆ Cell.spatialWords none N → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b, (∑ α ∈ S, d i j t α ^ 2) ≤ ε := by
    induction S using Finset.induction_on with
    | empty =>
      intro _ ε hε
      refine ⟨0,fun _ _ _ _ _ _ => ?_⟩
      rw [Finset.sum_empty]
      exact hε.le
    | @insert α S fresh ih =>
      intro sub ε hε
      obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp (sub (Finset.mem_insert_self α S))
      obtain ⟨p,one⟩ := word α len space _ (half_pos hε)
      obtain ⟨q,rest⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h)) _ (half_pos hε)
      refine ⟨max p q,?_⟩
      intro i hi j hj t ht
      obtain ⟨ip,iq⟩ := max_le_iff.mp hi
      obtain ⟨jp,jq⟩ := max_le_iff.mp hj
      rw [Finset.sum_insert fresh]
      exact (add_le_add (one i ip j jp t ht) (rest i iq j jq t ht)).trans_eq (add_halves ε)
  rw [Nat.sub_add_cancel hN]
  exact total _ (Finset.Subset.refl _)

variable {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1800000 in
theorem strong_induction (hr : 0 < R) (hp : ∀ i, 0 < period i) (a : ℝ) (ha : 0 < a)
    {r : ℝ} (gap : r < a) (b : ℝ) (V : ℕ → Space n → E)
    (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (per : ∀ i j, Function.Periodic (V i) ((axes hr period hp).period j))
    {N : ℕ} (hN : 1 ≤ N)
    (out : ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ x, time n x ∈ Icc 0 b →
      r < |longitudinal n x| → V i x = V j x)
    (top : ∃ G : ℝ, 0 < G ∧ ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ G)
    (low : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none 0 (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none (N-1) (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ ε := by
  let J := fun i t => Reg.smoothJet e (lower a) (upper a period) (Axes.origin e none)
    (spatial n) t (V i) (sm i)
  let d := fun i j t α => ‖J i t α - J j t α‖
  have mass (m i j : ℕ) (t : ℝ) :
      Reg.mass e none m (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t = ∑ α ∈ Cell.spatialWords none (m+1), d i j t α ^ 2 :=
    Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ (sm i) (sm j)
  simp only [mass] at top low ⊢
  refine strong_word_sum b hN d (fun _ _ _ _ => norm_nonneg _) ?_ top low
  obtain ⟨k,tail⟩ := out
  refine ⟨k,?_⟩
  intro i hi j hj t ht α hn l
  have outside (x : Space n) (hx : time n x = t) (far : r < |longitudinal n x|) :
      V i x = V j x :=
    tail i hi j hj x (hx.symm ▸ ht) far
  exact strong_interpolate hr hp a ha gap (sm i) (sm j) (per i) (per j) outside α hn l

end Cusp.Cartesian
