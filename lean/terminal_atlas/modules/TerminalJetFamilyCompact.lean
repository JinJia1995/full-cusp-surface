import TerminalLimitZeros

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology BigOperators

/-- Take one subsequence for a finite family of space-time graph jets. -/
theorem compact_jet_family {Z E : Type*} [MetricSpace Z] [CompactSpace Z]
    [NormedAddCommGroup E] [ProperSpace E] {m : ℕ}
    {s b : ℝ} (T : ℕ → ℝ) (F : ℕ → Fin m → ℝ → Z → E)
    (hs : ∀ i, s ≤ T i) {B₀ Bt Bx : Fin m → ℝ}
    (val : ∀ i j t, t ∈ Icc s (T i) → ∀ z, ‖F i j t z‖ ≤ B₀ j)
    (time : ∀ i j t u, t ∈ Icc s (T i) → u ∈ Icc s (T i) → ∀ z,
      ‖F i j t z-F i j u z‖ ≤ Bt j*|t-u|)
    (space : ∀ i j t, t ∈ Icc s (T i) → ∀ z z',
      ‖F i j t z-F i j t z'‖ ≤ Bx j*dist z z') :
    ∃ (φ : ℕ → ℕ) (G : Icc s b × Z → Fin m → E), StrictMono φ ∧ Continuous G ∧
      TendstoUniformly (fun i z j => F (φ i) j (min z.1.val (T (φ i))) z.2) G atTop := by
  let C : Fin m → ℝ := fun j => |B₀ j|+|Bt j|+|Bx j|
  let M : ℝ := 1+∑ j, C j
  have hn (j : Fin m) : 0 ≤ C j := by dsimp [C]; positivity
  have hM : 0 < M := by dsimp [M]; linarith only [(Finset.sum_nonneg (fun j _ => hn j) : 0 ≤ ∑ j : Fin m, C j)]
  have hC (j : Fin m) : C j ≤ M :=
    (Finset.single_le_sum (f := C) (fun k _ => hn k) (Finset.mem_univ j)).trans
      (by dsimp [M]; linarith)
  have hb₀ (j : Fin m) : B₀ j ≤ M := (le_abs_self _).trans
    ((show |B₀ j| ≤ C j by dsimp [C]; linarith only [abs_nonneg (Bt j),abs_nonneg (Bx j)]).trans (hC j))
  have hbt (j : Fin m) : Bt j ≤ M := (le_abs_self _).trans
    ((show |Bt j| ≤ C j by dsimp [C]; linarith only [abs_nonneg (B₀ j),abs_nonneg (Bx j)]).trans (hC j))
  have hbx (j : Fin m) : Bx j ≤ M := (le_abs_self _).trans
    ((show |Bx j| ≤ C j by dsimp [C]; linarith only [abs_nonneg (B₀ j),abs_nonneg (Bt j)]).trans (hC j))
  apply clamped_uniform_subseq (r := b) T (fun i t z j => F i j t z)
    (Metric.closedBall 0 M) (isCompact_closedBall _ _) hs
  · intro i t ht z
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hM.le]
    exact fun j => (val i j t ht z).trans (hb₀ j)
  · intro ε hε
    let δ := ε/(2*M)
    have hd : 0 < δ := div_pos hε (by positivity)
    refine ⟨δ,hd,?_⟩
    intro i t u ht hu z z' htu hx
    rw [dist_pi_lt_iff hε]
    intro j
    simp only [dist_eq_norm]
    have split : F i j t z - F i j u z' =
        (F i j t z - F i j u z) + (F i j u z - F i j u z') := by abel
    rw [split]
    have a := (time i j t u ht hu z).trans (mul_le_mul_of_nonneg_right (hbt j) (abs_nonneg _))
    have b' := (space i j u hu z z').trans (mul_le_mul_of_nonneg_right (hbx j) dist_nonneg)
    have eq : M*δ + M*δ = ε := by dsimp [δ]; field_simp; ring
    calc
      _ ≤ M*|t-u| + M*dist z z' := (norm_add_le _ _).trans (add_le_add a b')
      _ < M*δ + M*δ :=
        add_lt_add (mul_lt_mul_of_pos_left htu hM) (mul_lt_mul_of_pos_left hx hM)
      _ = ε := eq

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.compact_jet_family
