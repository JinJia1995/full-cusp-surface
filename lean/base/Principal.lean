import Rough

/-!
# The endpoint with every derivative on a coefficient

The differentiated coefficient difference multiplies the full first
derivative of the actual state. After its principal part is removed, the
other product uses a top derivative of a reference coefficient and one
derivative of the perturbation. Both are estimated before any loss from
the weight J.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {ι τ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype τ]

/-- All variables of q are included, prior to restricting the first
differential to the H variables in (weights-L). -/
def full (e : ι → E) (ν : τ → ι) (α : List ι) (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ)
    (f : F → ℝ) (q r : E → F) (x : E) : ℝ :=
  fderiv ℝ f (q x) (mixed e α (q - r) x) -
    ∑ j, fderiv ℝ (A j) (q x) (mixed e α (q - r) x) *
      directional e (ν j) (Z j ∘ q) x

/-- Move the first derivative difference onto the reference coefficient.
The scalar d will be the first differential applied to the top perturbation. -/
theorem principal_entry (e : ι → E) (i : ι) (α : List ι)
    {q r : E → F} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    {a : F → ℝ} (ha : ContDiff ℝ ∞ a) (Z : F →L[ℝ] ℝ) (x : E) (d : ℝ) :
    mixed e α ((a ∘ q) - (a ∘ r)) x * mixed e [i] (Z ∘ r) x +
      mixed e α (a ∘ q) x * mixed e [i] ((Z ∘ q) - (Z ∘ r)) x =
    d * mixed e [i] (Z ∘ q) x +
      (mixed e α ((a ∘ q) - (a ∘ r)) x - d) * mixed e [i] (Z ∘ q) x +
      mixed e α (a ∘ r) x * mixed e [i] ((Z ∘ q) - (Z ∘ r)) x := by
  rw [mixed_sub e α (ha.comp hq) (ha.comp hr),
    mixed_sub e [i] (Z.contDiff.comp hq) (Z.contDiff.comp hr), Pi.sub_apply, Pi.sub_apply]
  ring

variable {T Ω : Type*} {e : ι → E} {A : τ → F → ℝ} {f : F → ℝ}
  {X : T → Ω → E} {q r : T → E → F} {α : List ι}

/-- Exact regrouping on each graph slice. No estimate on the background
or assumption about the order of α is used in the identity. -/
theorem principal_identity (e : ι → E) (ν : τ → ι) (α : List ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ)
    (X : T → Ω → E) (q r : T → E → F) (s : T) (x : Ω)
    (hq : ContDiff ℝ ∞ (q s)) (hr : ContDiff ℝ ∞ (r s)) :
    mixed e α ((f ∘ q s) - (f ∘ r s)) (X s x) -
      Difference.coefficientPart e ν α (entries A (q s)) (entries A (r s))
        (components Z (q s)) (components Z (r s)) (X s x) -
      full e ν α A Z f (q s) (r s) (X s x) =
    residue e α f X q r s x -
      (∑ j, residue e α (A j) X q r s x * directional e (ν j) (Z j ∘ q s) (X s x)) -
      ∑ j, mixed e α (A j ∘ r s) (X s x) *
        mixed e [ν j] ((Z j ∘ q s) - (Z j ∘ r s)) (X s x) := by
  have he : Difference.coefficientPart e ν α (entries A (q s)) (entries A (r s))
      (components Z (q s)) (components Z (r s)) (X s x) =
      (∑ j, fderiv ℝ (A j) (q s (X s x)) (mixed e α (q s - r s) (X s x)) *
        directional e (ν j) (Z j ∘ q s) (X s x)) +
      (∑ j, residue e α (A j) X q r s x * directional e (ν j) (Z j ∘ q s) (X s x)) +
      ∑ j, mixed e α (A j ∘ r s) (X s x) *
        mixed e [ν j] ((Z j ∘ q s) - (Z j ∘ r s)) (X s x) := by
    rw [Difference.coefficientPart, Finset.sum_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact principal_entry e (ν j) α hq hr (hA j) (Z j) (X s x)
      (fderiv ℝ (A j) (q s (X s x)) (mixed e α (q s - r s) (X s x)))
  rw [he, full, residue]
  abel

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [DecidableEq ι] {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {t : ι} {K : Set F} {C B : ℝ}

/-- A single first derivative lies strictly below N, even in the time direction.
The weight is that of order N with time count p. -/
theorem Data.first_control (h : Data m P d N e t X q r K C) (i : ι) (p : ℕ)
    (Z : F →L[ℝ] ℝ) (htop : 2*s₀ d ≤ (N : ℝ)) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s x => mixed e [i] ((Z ∘ q s) - (Z ∘ r s)) (X s x)) := by
  have hn : 1 < N := by
    have h' : (1:ℝ) < N := by
      unfold s₀ at htop
      linarith only [htop, sob_ge_two h.dim]
    exact_mod_cast h'
  have hc : [i].count t ≤ p+1 := by
    rw [List.count_cons]
    simp only [List.count_nil]
    split <;> omega
  have base : Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (magnitude e X q r [i]) := by
    have h' := Selection.lower_order (p := p) h.bounds {[i]} (Finset.singleton_nonempty _)
      h.dim htop (by simp) (by simpa only [Finset.sum_singleton] using hc) (by
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact hn)
    simpa only [Finset.prod_singleton] using h'
  refine base.scale (norm_nonneg Z) ?_
  intro s x
  rw [magnitude, norm_norm]
  exact projection_difference e [i] (h.state s) (h.ref s) Z (X s x)

/-- The highest coefficient part, after subtraction of the full first
differential, gains μ^(1/10). The two uniform bounds are for undifferenced
reference coefficients and the first derivatives of the actual state. -/
theorem Data.principal (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (ha : 0 < α.length) (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (fun s x => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s x) -
        Difference.coefficientPart e ν α (entries A (q s)) (entries A (r s))
          (components Z (q s)) (components Z (r s)) (X s x) -
        full e ν α A Z f (q s) (r s) (X s x)) := by
  have hw (s : T) := (Selection.adjusted_pos P d N (α.count t) (1/10) s).le
  have a := Control.sum (m := m) (P := Selection.flat P) Finset.univ
    (fun j s x => residue e α (A j) X q r s x * directional e (ν j) (Z j ∘ q s) (X s x))
    hw (by
      intro j _
      refine (h.residue_control (hA j) ha hn htop).scale hB ?_
      intro s x
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (dz j s x) (norm_nonneg _))
  have b := Control.sum (m := m) (P := Selection.flat P) Finset.univ
    (fun j s x => mixed e α (A j ∘ r s) (X s x) *
      mixed e [ν j] ((Z j ∘ q s) - (Z j ∘ r s)) (X s x))
    hw (by
      intro j _
      refine (h.first_control (ν j) (α.count t) (Z j) htop).scale hB ?_
      intro s x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bg j s x) (norm_nonneg _))
  have c := h.residue_control hf ha hn htop
  refine (RowBound.control_sub hw (RowBound.control_sub hw c a) b).of_eq ?_
  exact fun s x => principal_identity e ν α hA Z f X q r s x (h.state s) (h.ref s)

end
end Cusp.Composition
