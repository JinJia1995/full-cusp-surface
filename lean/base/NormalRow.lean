import Short
import RowBound
import Rough

/-!
# Differentiating a normal equation at order N − 1

The undifferentiated coefficients multiply derivatives of order N.
Removing these terms leaves a differentiated source and a sum of products
in which both orders are strictly smaller than N. The equation is needed
only on a neighborhood of each evaluation point.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff Topology
noncomputable section

variable {ι τ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype τ] {e : ι → E}

/-- Keep the first direction of each differentiated component at the
head of its word, so the order and time count are read off directly. -/
theorem normal_expansion (a : ι) (ν : τ → ι) (β : List ι)
    {u g : E → ℝ} {B v : τ → E → ℝ} {x : E}
    (hg : ContDiff ℝ ∞ g) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (eq : Commutator.directional e a u =ᶠ[𝓝 x] g + Difference.row e ν B v) :
    mixed e (a :: β) u x - (∑ j, B j x * mixed e (ν j :: β) (v j) x) =
      mixed e β g x + Difference.commutator e ν β B v x := by
  have he : mixed e (a :: β) u x =
      Commutator.mixed (Commutator.directional e) β (g + Difference.row e ν B v) x :=
    (Difference.mixed_congr e β eq).eq_of_nhds
  rw [Commutator.mixed_add (Commutator.smooth_rules e) β hg (row_smooth e ν hB hv),
    Difference.differentiate_row e ν β hB hv, Pi.add_apply, Pi.add_apply] at he
  have main : Difference.row e ν B (Difference.column e β v) x =
      ∑ j, B j x * mixed e (ν j :: β) (v j) x := by
    rw [Difference.row, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.mul_apply, Difference.column,
      ← Commutator.commute_mixed (Commutator.smooth_rules e) β (ν j) (hv j)]
    rfl
  rw [he, main, scalar_mixed]
  abel

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Family T Ω} {d N p : ℕ} {t : ι} {X : T → Ω → E} {q r : T → E → F}
  {K : Set F} {C : ℝ} {β : List ι} {A : τ → F → ℝ} {f : F → ℝ}

/-- The split puts at least one derivative on the coefficient, so even
with its initial direction the state has order at most the length of β. -/
theorem Data.short_commutator (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (htop : 2*s₀ d ≤ (N : ℝ)) (hn : β.length + 1 = N) (hp : β.count t ≤ p) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s x => Difference.commutator e ν β (entries A (q s))
        (components Z (q s) - components Z (r s)) (X s x)) := by
  have hw (s : T) := (Selection.adjusted_pos P d N p (1/10) s).le
  refine RowBound.control_row X (fun j s =>
    Commutator.terms (Commutator.directional e) 1 β (A j ∘ q s)
      (Commutator.directional e (ν j) ((Z j ∘ q s) - (Z j ∘ r s)))) hw ?_
  intro j
  refine RowBound.control_terms e X 1 β (ν j) (fun s => A j ∘ q s)
    (fun s => (Z j ∘ q s) - (Z j ∘ r s)) hw ?_
  intro a b hab
  obtain ⟨_, ha, hb, ht⟩ := Difference.commutator_orders hab t (ν j)
  have ho := (Commutator.order_of_split hab).2
  exact h.short_attached (hA j) (Z j) htop (by omega) (by omega)
    (by rw [List.length_cons]; omega) (by rw [ht]; split <;> omega)

/-- A normal derivative of the projected difference is prescribed locally.
The estimate removes precisely the terms with all β derivatives on the state. -/
theorem Data.normal_error (h : Data m P d N e t X q r K C) (a : ι) (W : F →L[ℝ] ℝ)
    (ν : τ → ι) (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f)
    (eq : ∀ s x, Commutator.directional e a ((W ∘ q s) - (W ∘ r s)) =ᶠ[𝓝 (X s x)]
      ((f ∘ q s) - (f ∘ r s)) + Difference.row e ν (entries A (q s))
        (components Z (q s) - components Z (r s)))
    (htop : 2*s₀ d ≤ (N : ℝ)) (hn : β.length + 1 = N) (hp : β.count t ≤ p) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s x => mixed e (a :: β) ((W ∘ q s) - (W ∘ r s)) (X s x) -
        ∑ j, A j (q s (X s x)) * mixed e (ν j :: β) ((Z j ∘ q s) - (Z j ∘ r s)) (X s x)) := by
  have hl : β.length < N := by omega
  have src := h.short_coefficient hf htop hl (hp.trans (Nat.le_succ p))
  have comm := h.short_commutator ν hA Z htop hn hp
  refine (src.add comm (fun s => (Selection.adjusted_pos P d N p (1/10) s).le)).of_eq ?_
  intro s x
  exact normal_expansion a ν β (e := e) (B := entries A (q s))
    (v := components Z (q s) - components Z (r s))
    ((hf.comp (h.state s)).sub (hf.comp (h.ref s)))
    (fun j => (hA j).comp (h.state s))
    (fun j => ((Z j).contDiff.comp (h.state s)).sub ((Z j).contDiff.comp (h.ref s)))
    (eq s x)

end
end Cusp.Composition
