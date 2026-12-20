import SlabBounds
import SlabInput

/-!
# Uniform Cauchy estimates on a physical slab

The comparison estimate reads the initial mass on a larger cell. Its
constant G and the embedding constant C are fixed before we choose the
tail of the sequence. An initial mass at most r²/G then gives a pointwise
error at most C r throughout the slab, also for each spatial derivative.
-/

namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Chain Weights
open scoped ContDiff

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem slab_cauchy (hr : 0 < R) (hp : ∀ i, 0 < period i) (a : ℝ) (ha : 0 < a)
    (b d G : ℝ) (hG : 0 < G) {W : ℕ → Space n → E}
    (sm : ∀ i, ContDiff ℝ ∞ (W i))
    (per : ∀ i j, Function.Periodic (W i) ((axes hr period hp).period j))
    (init : SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W 0)
    (est : ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none (sob (n+1)) (lower a) (upper a period) (Axes.origin e none)
        (spatial n) (W i) (W j) t ≤
      G * Reg.mass e none (sob (n+1)) (lower d) (upper d period) (Axes.origin e none)
        (spatial n) (W i) (W j) 0) :
    ∀ α : List (Index n), α.length ≤ 1 → none ∉ α →
      UniformCauchySeqOn (fun i => mixed e α (W i)) atTop
        {x | time n x ∈ Icc 0 b ∧ |longitudinal n x| ≤ a} := by
  obtain ⟨C,hC,embed⟩ := slab_low (E := E) (K := 0) (N := sob (n+1)) hr hp ha
    (by rw [zero_add])
  obtain ⟨k,compare⟩ := est
  intro α hα hn
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  let r := ε / (C+1)
  have hrpos : 0 < r := div_pos hε (by positivity)
  have small : C * r < ε := calc
    C * r < (C+1) * r := mul_lt_mul_of_pos_right (lt_add_one _) hrpos
    _ = ε := mul_div_cancel₀ _ (by positivity : C+1 ≠ 0)
  obtain ⟨m,start⟩ := slab_mass_cauchy hr period hp d sm init (r^2/G)
    (div_pos (pow_pos hrpos _) hG)
  refine ⟨max k m, fun i hi j hj x hx => ?_⟩
  obtain ⟨ik,im⟩ := max_le_iff.mp hi
  obtain ⟨jk,jm⟩ := max_le_iff.mp hj
  have bound := (compare i ik j jk (time n x) hx.1).trans
    (mul_le_mul_of_nonneg_left (start i im j jm) hG.le)
  rw [mul_div_cancel₀ _ hG.ne'] at bound
  have root := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq hrpos.le)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (embed (W i) (W j) (sm i) (sm j) (per i) (per j) _ x rfl hx.2 α hα hn)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left root hC) small)

end Cusp.Cartesian
