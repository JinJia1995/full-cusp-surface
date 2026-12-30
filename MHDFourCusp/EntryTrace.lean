import MHDFourCusp.CoefficientSupport
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Time derivatives on the moving strip at entry

We estimate composition with the ray directly by the product and chain
rules. The order of the Taylor expansion in the amplitude is independent
of the number of derivatives in time and space.
-/

noncomputable section
namespace MHDFourCusp.CoefficientSupport
open Set Filter
open scoped Topology

/-- Value and time derivatives up to order `n` bounded at `t`.
Each differentiation is legitimate on a neighbourhood of `t`. -/
def TimeBound (t B : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => |f t| ≤ B
  | n + 1, f => |f t| ≤ B ∧ (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧
      TimeBound t B n (deriv f)

/-- The analogous bound for every word of at most `n` physical derivatives
in the two directions `(1,0)` and `(0,1)`. -/
def PhysicalBound (p : ℝ × ℝ) (B : ℝ) : ℕ → (ℝ × ℝ → ℝ) → Prop
  | 0, W => |W p| ≤ B
  | n + 1, W => |W p| ≤ B ∧ (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ W q) ∧
      PhysicalBound p B n (fun q => fderiv ℝ W q (1, 0)) ∧
      PhysicalBound p B n (fun q => fderiv ℝ W q (0, 1))

namespace TimeBound

variable {t B C : ℝ} {n : ℕ} {f g : ℝ → ℝ}

theorem value (h : TimeBound t B n f) : |f t| ≤ B := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem lower (h : TimeBound t B (n + 1) f) : TimeBound t B n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem at_order (h : TimeBound t B n f) {r : ℕ} (hr : r ≤ n) : |iteratedDeriv r f t| ≤ B := by
  induction r generalizing n f with
  | zero => rw [iteratedDeriv_zero]; exact h.value
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ']
      exact ih h.2.2 (Nat.le_of_succ_le_succ hr)

theorem congr (h : TimeBound t B n f) (he : f =ᶠ[𝓝 t] g) : TimeBound t B n g := by
  induction n generalizing f g with
  | zero => change |g t| ≤ B; rw [← he.self_of_nhds]; exact h.value
  | succ n ih =>
    refine ⟨he.self_of_nhds ▸ (h.1 : |f t| ≤ B), ?_, ih h.2.2 he.deriv⟩
    filter_upwards [h.2.1, he.eventuallyEq_nhds] with s hd he'
    exact hd.congr_of_eventuallyEq he'.symm

theorem add (hf : TimeBound t B n f) (hg : TimeBound t C n g) :
    TimeBound t (B + C) n (fun s => f s + g s) := by
  have hv := (abs_add_le (f t) (g t)).trans (add_le_add hf.value hg.value)
  induction n generalizing f g with
  | zero => exact hv
  | succ n ih =>
    refine ⟨hv, ?_, ?_⟩
    · filter_upwards [hf.2.1, hg.2.1] with s df dg
      exact df.add dg
    · have hsum := ih hf.2.2 hg.2.2
        ((abs_add_le _ _).trans (add_le_add hf.2.2.value hg.2.2.value))
      apply hsum.congr
      filter_upwards [hf.2.1, hg.2.1] with s df dg
      exact (df.hasDerivAt.add dg.hasDerivAt).deriv.symm

/-- A product costs at most `2^n` by applying the ordinary two-term rule
at each differentiation. -/
theorem mul (hf : TimeBound t B n f) (hg : TimeBound t C n g) :
    TimeBound t (2 ^ n * B * C) n (fun s => f s * g s) := by
  induction n generalizing f g with
  | zero =>
    change |f t * g t| ≤ 2 ^ 0 * B * C
    rw [pow_zero, one_mul, abs_mul]
    exact mul_le_mul hf.value hg.value (abs_nonneg _) ((abs_nonneg _).trans hf.value)
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]
      have hB := (abs_nonneg _).trans hf.value
      exact mul_le_mul
        (hf.value.trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))))
        hg.value (abs_nonneg _) (mul_nonneg (by positivity) hB)
    · filter_upwards [hf.2.1, hg.2.1] with s df dg
      exact df.mul dg
    · have hsum := (ih hf.2.2 hg.lower).add (ih hf.lower hg.2.2)
      rw [show (2:ℝ) ^ (n+1) * B * C = 2 ^ n * B * C + 2 ^ n * B * C by ring]
      apply hsum.congr
      filter_upwards [hf.2.1, hg.2.1] with s df dg
      exact (df.hasDerivAt.mul dg.hasDerivAt).deriv.symm

end TimeBound

/-- At the next order the derivative in time costs one copy of the
previous bound and the term with the velocity costs `2^n K` copies. -/
def traceFactor (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + 2 ^ n * K) * traceFactor K n

theorem traceFactor_ge_one {K : ℝ} (hK : 0 ≤ K) (n : ℕ) : 1 ≤ traceFactor K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [traceFactor]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih

variable {t B K : ℝ} {Y : ℝ → ℝ} {W : ℝ × ℝ → ℝ} {N : ℕ}

/-- Chain rule through all orders at a point. The path itself need not be
small. Only its derivatives enter `traceFactor`. -/
theorem PhysicalBound.trace (h : PhysicalBound (t, Y t) B N W) (hK : 0 ≤ K)
    (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Y s)
    (hb : TimeBound t K (N - 1) (deriv Y)) :
    TimeBound t (traceFactor K N * B) N (fun s => W (s, Y s)) := by
  induction N generalizing W with
  | zero =>
    rw [traceFactor, one_mul]
    exact h
  | succ n ih =>
    have hpath : TimeBound t K (n - 1) (deriv Y) := by
      cases n with
      | zero => exact hb
      | succ n => exact TimeBound.lower hb
    have hc := (continuousAt_id' t).prodMk hy.self_of_nhds.continuousAt
    have hw : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ W (s, Y s) := hc.tendsto.eventually h.2.1
    refine ⟨?_, ?_, ?_⟩
    · exact h.1.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h.1)
        (traceFactor_ge_one hK _))
    · filter_upwards [hw, hy] with s hw' hy'
      exact hw'.comp s (differentiableAt_id'.prodMk hy')
    · have ht := ih h.2.2.1 hpath
      have hx := ih h.2.2.2 hpath
      have hsum := ht.add ((show TimeBound t K n (deriv Y) from hb).mul hx)
      rw [traceFactor, show (1 + (2:ℝ) ^ n * K) * traceFactor K n * B =
        traceFactor K n * B + 2 ^ n * K * (traceFactor K n * B) by ring]
      apply hsum.congr
      filter_upwards [hw, hy] with s hw' hy'
      have hder := (hw'.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk hy'.hasDerivAt)).deriv
      change _ = deriv (W ∘ fun z => (z, Y z)) s
      rw [hder, show ((1, deriv Y s) : ℝ × ℝ) =
        (1, 0) + deriv Y s • ((0, 1) : ℝ × ℝ) by ext <;> simp,
        map_add, map_smul, smul_eq_mul]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {F : Frame ι} {H : Coefficients ι} {n : ℕ} {T : ℝ}

/-- Entry bound for the weak waves in the coordinates of family `i`.
Take `Y s = Xᵢ(s,a)` and `W` the physical field of family `j`. The error
hypothesis is entirely in physical coordinates. -/
theorem Hierarchy.trace_entry (h : Hierarchy F H n T) {ε A a : ℝ}
    {i j : ι} (hij : i ≠ j) (ht : t ∈ Ioo 0 T)
    (hA : F.radius n + 1 < A) (hl : 4 * A / F.δ < t)
    (ha : |a| ≤ A) (he : |Y t - F.c i * t - a| ≤ 1)
    (hK : 0 ≤ K) (hy : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Y s)
    (hb : TimeBound t K (N - 1) (deriv Y))
    (hR : PhysicalBound (t, Y t) (B * ε ^ (n + 1)) N (W - H.polynomial n ε j))
    {r : ℕ} (hr : r ≤ N) :
    |iteratedDeriv r (fun s => W (s, Y s)) t| ≤ traceFactor K N * B * ε ^ (n + 1) := by
  have hx := other_geometry hij hA hl ha he
  have hc := (continuousAt_id' t).prodMk hy.self_of_nhds.continuousAt
  have hg := h.remainder_germ ε W (p := (t, Y t)) ht hx
  have hg' := hg.symm.comp_tendsto hc.tendsto
  rw [mul_assoc]
  exact ((hR.trace hK hy hb).congr hg').at_order hr

end MHDFourCusp.CoefficientSupport
end
