import SliceData
import Uniform
import ColumnIntegral

/-!
# Comparison after inserting the spatial cutoff

On a fixed slice, the full strip density is the sum of all the original
squares with their derivative weights. The two tested densities need only
reproduce the corresponding sum of test squares multiplied by χ².
The omitted part of the original density is kept on the collar. Its
integral is needed only for the lower estimate of the tested energy.
-/

namespace Cusp.StripNorm

open MeasureTheory Frame Slice Equivalence
noncomputable section

variable {ι κ D E Ω T : Type*} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Ω]

/-- Density of the original strip norm, before integration in space. -/
def fullDensity (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) (φ : T → D → ℝ) (s : T) (z : Ω) : ℝ :=
  ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * term P N e X u φ α s z

/-- The part of the original squares left outside the cutoff. -/
def outside (χ : Ω → ℝ) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) (φ : T → D → ℝ) (s : T) (z : Ω) : ℝ :=
  (1 - χ z ^ 2) * fullDensity P d N e t X u φ s z

namespace Energy

variable {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u : T → D → Q ι E} {φ : T → D → ℝ}

theorem full_nonneg (s : T) (z : Ω) : 0 ≤ fullDensity P d N e t X u φ s z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (term_pos s z)

variable {I L : Type*} {S : Finset I} {R : Finset L} {β : I → ℝ} {γ : L → ℝ}
  {a b τ K ε : ℝ} {χ : Ω → ℝ} {test : List κ → Ω → ℝ}
  {f : I → Spatial.Density Ω a b} {g : L → Spatial.Density Ω a b}

/-- The pointwise comparison has two directions. Both use the same K
as the comparison for one word, even when the number of words grows. -/
theorem cutoff_point (s : T) (hK : 1 ≤ K) (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (htest : ∀ α : List κ, α.length ≤ N → ∀ z,
      Compare K (test α z) (term P N e X u φ α s z))
    (heq : ∀ z, Orders.combine S β (P.μ s) (fun i => (f i).val τ) z +
        Orders.combine R γ (P.μ s) (fun j => (g j).val τ) z =
      χ z ^ 2 * ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z)
    (z : Ω) :
    let q := Orders.combine S β (P.μ s) (fun i => (f i).val τ) z +
      Orders.combine R γ (P.μ s) (fun j => (g j).val τ) z
    q ≤ K * fullDensity P d N e t X u φ s z ∧
      fullDensity P d N e t X u φ s z ≤ K * (q + outside χ P d N e t X u φ s z) := by
  have hc : Compare K
      (∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z)
      (fullDensity P d N e t X u φ s z) :=
    Compare.finset_sum hK fun α hα => (htest α (mem_words.mp hα) z).scale (sq_nonneg _)
  have hs := hc.scale (sq_nonneg (χ z))
  have hle : χ z ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (hχ z).1 (hχ z).2 2
  have hp : 0 ≤ fullDensity P d N e t X u φ s z := full_nonneg s z
  have ho := mul_nonneg (sub_nonneg.mpr hle) hp
  dsimp only
  rw [heq z]
  refine ⟨hs.forward.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp hle)
    (zero_le_one.trans hK)), ?_⟩
  have hr := (hs.add ho).reverse
  rw [← add_mul, add_sub_cancel, one_mul] at hr
  exact hr

variable [MeasurableSpace Ω] {m : Measure Ω}

theorem full_cont (h : Energy m P d N e t X u φ) (s : T) :
    Continuous (fullDensity P d N e t X u φ s) :=
  continuous_finset_sum _ fun α _ => continuous_const.mul (h.term_cont α s)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

theorem full_identity (h : Energy m P d N e t X u φ) (s : T) :
    P.F s ^ 2 = ∫ z, fullDensity P d N e t X u φ s z ∂m := by
  rw [← h.identity s, total]
  unfold fullDensity
  rw [integral_finset_sum _ (fun α _ =>
    (Cusp.Spatial.integrable_slice m (h.term_cont α s)).const_mul
      (Slice.weight P d α.length (α.count t) s ^ 2))]
  simp only [integral_const_mul]

/-- Construct the comparison required by the integrated argument on
one slice. The collar integral is a scalar input. Neither the derivative
of that integral nor derivatives of χ are needed. -/
def cover (h : Energy m P d N e t X u φ) (s : T) (hK : 1 ≤ K) (cχ : Continuous χ)
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (htest : ∀ α : List κ, α.length ≤ N → ∀ z,
      Compare K (test α z) (term P N e X u φ α s z))
    (heq : ∀ z, Orders.combine S β (P.μ s) (fun i => (f i).val τ) z +
        Orders.combine R γ (P.μ s) (fun j => (g j).val τ) z =
      χ z ^ 2 * ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z)
    (hε : (∫ z, outside χ P d N e t X u φ s z ∂m) ≤ ε ^ 2) :
    Integrated.Comparison m S R β γ f g τ (P.μ s) K (P.F s) ε where
  P := fullDensity P d N e t X u φ s
  O := outside χ P d N e t X u φ s
  ip := Cusp.Spatial.integrable_slice m (h.full_cont s)
  io := Cusp.Spatial.integrable_slice m
    ((continuous_const.sub (cχ.pow 2)).mul (h.full_cont s))
  norm := h.full_identity s
  collar := hε
  bound z := (cutoff_point s hK hχ htest heq z).2

/-- The tested energy is bounded by the full norm with no collar loss. -/
theorem cover_upper (h : Energy m P d N e t X u φ) (s : T) (hK : 1 ≤ K)
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (htest : ∀ α : List κ, α.length ≤ N → ∀ z,
      Compare K (test α z) (term P N e X u φ α s z))
    (heq : ∀ z, Orders.combine S β (P.μ s) (fun i => (f i).val τ) z +
        Orders.combine R γ (P.μ s) (fun j => (g j).val τ) z =
      χ z ^ 2 * ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z)
    (μ : ℝ → ℝ) (hμ : μ τ = P.μ s) :
    Orders.energy m S β μ f τ + Orders.energy m R γ μ g τ ≤ K * P.F s ^ 2 := by
  have hi := Orders.int_combine m S β (P.μ s) (fun i _ => Spatial.Density.int_val m (f i) τ)
  have hj := Orders.int_combine m R γ (P.μ s) (fun j _ => Spatial.Density.int_val m (g j) τ)
  have hp := Cusp.Spatial.integrable_slice m (h.full_cont s)
  have hm := integral_mono (hi.add hj) (hp.const_mul K)
    (fun z => (cutoff_point s hK hχ htest heq z).1)
  rw [integral_add' hi hj, integral_const_mul, ← h.full_identity s, ← hμ,
    Orders.energy_identity m S β μ f, Orders.energy_identity m R γ μ g] at hm
  exact hm

/-- The reverse estimate includes precisely the allowed collar integral. -/
theorem cover_lower (h : Energy m P d N e t X u φ) (s : T) (hK : 1 ≤ K) (cχ : Continuous χ)
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (htest : ∀ α : List κ, α.length ≤ N → ∀ z,
      Compare K (test α z) (term P N e X u φ α s z))
    (heq : ∀ z, Orders.combine S β (P.μ s) (fun i => (f i).val τ) z +
        Orders.combine R γ (P.μ s) (fun j => (g j).val τ) z =
      χ z ^ 2 * ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z)
    (hε : (∫ z, outside χ P d N e t X u φ s z ∂m) ≤ ε ^ 2)
    (μ : ℝ → ℝ) (hμ : μ τ = P.μ s) :
    P.F s ^ 2 ≤ K * (Orders.energy m S β μ f τ + Orders.energy m R γ μ g τ + ε ^ 2) := by
  have hc := h.cover s hK cχ hχ htest heq hε
  rw [← hμ] at hc
  exact Integrated.compare (zero_le_one.trans hK) hc

end Energy
end
end Cusp.StripNorm
