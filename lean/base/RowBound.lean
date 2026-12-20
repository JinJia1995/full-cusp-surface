import Difference
import Indexing
import Selection
import FaadiBruno

/-!
# The rough estimate for one full commuted row

We first sum over Leibniz assignments, keeping repeated directions distinct.
Then we sum the matrix entries in the row. Only a fixed reference derivative
may have order n + 1. The empty word retains the inhomogeneous reference term.
-/

namespace Cusp.RowBound

noncomputable section
open MeasureTheory Slice Selection Commutator
open scoped ContDiff

variable {T Ω E ι τ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

section Sums

variable {m : Measure Ω} [IsFiniteMeasure m] {R : Slice.Family T Ω} {w : T → ℝ}

theorem control_sub {f g : T → Ω → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hf : Control m R w f) (hg : Control m R w g) :
    Control m R w (fun s x => f s x - g s x) := by
  have hneg : Control m R w (fun s x => -g s x) :=
    hg.mono fun _ _ => le_of_eq (norm_neg _)
  exact (hf.add hneg hw).of_eq fun _ _ => sub_eq_add_neg _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- This sum is taken in the function space before restricting to a slice. -/
theorem control_row [Fintype τ] (X : T → Ω → E) (g : τ → T → E → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hg : ∀ j, Control m R w (fun s x => g j s (X s x))) :
    Control m R w (fun s x => (∑ j, g j s) (X s x)) := by
  have h := Control.sum (m := m) (P := R) Finset.univ (fun j s x => g j s (X s x))
    hw (fun j _ => hg j)
  exact h.of_eq fun _ _ => Finset.sum_apply _ _ _

/-- The first direction d on the state is present before the derivative
word is distributed. The sum is a list sum so multiplicities are preserved. -/
theorem control_terms (e : ι → E) (X : T → Ω → E) (k : ℕ) (α : List ι) (d : ι)
    (F Y : T → E → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : ∀ a b, (a,b) ∈ splits k α → Control m R w (fun s x =>
      Chain.mixed e a (F s) (X s x) * Chain.mixed e (d :: b) (Y s) (X s x))) :
    Control m R w (fun s x =>
      terms (directional e) k α (F s) (directional e d (Y s)) (X s x)) := by
  unfold terms
  generalize hl : splits k α = l at *
  clear hl
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Pi.zero_apply]
    exact Control.zero m R w
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply]
    exact (h a b List.mem_cons_self).add
      (ih fun i j hij => h i j (List.mem_cons_of_mem _ hij)) hw

end Sums

variable [Fintype τ]

/-- Expand only the forcing part of (comm). No derivative of the
perturbed state is placed in this product. -/
theorem expand_forcing (e : ι → E) (ν : τ → ι) (α : List ι)
    {A A₀ z₀ : τ → E → ℝ} {f f₀ : E → ℝ}
    (hf : ContDiff ℝ ∞ (f - f₀))
    (hA : ∀ j, ContDiff ℝ ∞ (A j - A₀ j)) (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j)) :
    mixed (directional e) α (Difference.forcing e ν A A₀ z₀ f f₀) =
      Chain.mixed e α (f - f₀) -
      ∑ j, terms (directional e) 0 α (A j - A₀ j) (directional e (ν j) (z₀ j)) := by
  let g := fun j => (A - A₀) j * directional e (ν j) (z₀ j)
  have hs (j : τ) : ContDiff ℝ ∞ (g j) :=
    (hA j).mul ((smooth_rules e).stable (ν j) (hz₀ j))
  have hr : ContDiff ℝ ∞ (Difference.row e ν (A - A₀) z₀) :=
    Difference.smooth_sum Finset.univ hs
  rw [Difference.forcing, Difference.mixed_sub e α hf hr, Difference.row,
    Difference.mixed_sum e α Finset.univ (f := g) hs, Chain.scalar_mixed]
  exact congrArg (mixed (directional e) α (f - f₀) - ·)
    (Finset.sum_congr rfl fun j _ =>
      leibniz (smooth_rules e) α (hA j) ((smooth_rules e).stable (ν j) (hz₀ j)))

variable [DecidableEq ι]

/-- Assumptions sf and sa concern the derivatives of differences of smooth
fields. The product assumption concerns a differentiated actual coefficient
times a derivative of the state difference. All order restrictions are
verified here for the terms of the commuted equation. -/
theorem rough (m : Measure Ω) [IsFiniteMeasure m] (P : Slice.Family T Ω)
    (d n p : ℕ) (e : ι → E) (t : ι) (X : T → Ω → E) (ν : τ → ι) (α : List ι)
    {A A₀ z z₀ : T → τ → E → ℝ} {f f₀ : T → E → ℝ} {C : ℝ}
    (hn : α.length ≤ n) (hp : α.count t ≤ p)
    (hf : ∀ s, ContDiff ℝ ∞ (f s - f₀ s))
    (hA : ∀ s j, ContDiff ℝ ∞ (A s j - A₀ s j))
    (hz₀ : ∀ s j, ContDiff ℝ ∞ (z₀ s j)) (hc : 0 ≤ C)
    (hbg : ∀ j (β : List ι), β.length ≤ n+1 → ∀ s x,
      ‖Chain.mixed e β (z₀ s j) (X s x)‖ ≤ C)
    (sf : ∀ β : List ι, β.length ≤ n → β.count t ≤ p →
      Control m (flat P) (adjusted P d n p (-4/5))
        (fun s x => Chain.mixed e β (f s - f₀ s) (X s x)))
    (sa : ∀ j (β : List ι), β.length ≤ n → β.count t ≤ p →
      Control m (flat P) (adjusted P d n p (-4/5))
        (fun s x => Chain.mixed e β (A s j - A₀ s j) (X s x)))
    (prod : ∀ j (a b : List ι), a.length ≤ n → (ν j :: b).length ≤ n →
      a.length + (ν j :: b).length ≤ n+1 → a.count t + (ν j :: b).count t ≤ p+1 →
      Control m (flat P) (adjusted P d n p (-4/5))
        (fun s x => Chain.mixed e a (A s j) (X s x) *
          Chain.mixed e (ν j :: b) (z s j - z₀ s j) (X s x))) :
    Control m (flat P) (adjusted P d n p (-4/5))
      (fun s x => Difference.error e ν α (A s) (A₀ s) (z s) (z₀ s) (f s) (f₀ s) (X s x)) := by
  let w := adjusted P d n p (-4/5)
  have hw (s : T) : 0 ≤ w s := (adjusted_pos P d n p (-4/5) s).le
  have bg : Control m (flat P) w (fun s x =>
      (∑ j, terms (directional e) 0 α (A s j - A₀ s j)
        (directional e (ν j) (z₀ s j))) (X s x)) := by
    refine control_row X (fun j s => terms (directional e) 0 α (A s j - A₀ s j)
      (directional e (ν j) (z₀ s j))) hw ?_
    intro j
    refine control_terms e X 0 α (ν j) (fun s => A s j - A₀ s j)
      (fun s => z₀ s j) hw ?_
    intro a b hab
    have ho := (order_of_split hab).2
    have ht := count_of_split hab t
    have hb : (ν j :: b).length ≤ n + 1 := by rw [List.length_cons]; omega
    refine (sa j a (by omega) (by omega)).scale hc ?_
    intro s x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbg j _ hb s x) (norm_nonneg _)
  have comm : Control m (flat P) w (fun s x =>
      Difference.commutator e ν α (A s) (z s - z₀ s) (X s x)) := by
    refine control_row X (fun j s => terms (directional e) 1 α (A s j)
      (directional e (ν j) (z s j - z₀ s j))) hw ?_
    intro j
    refine control_terms e X 1 α (ν j) (fun s => A s j)
      (fun s => z s j - z₀ s j) hw ?_
    intro a b hab
    obtain ⟨_, ha, hb, ht⟩ := Difference.commutator_orders hab t (ν j)
    have ho := (order_of_split hab).2
    exact prod j a b (ha.trans hn) (hb.trans hn)
      (by rw [List.length_cons]; omega) (by rw [ht]; split <;> omega)
  refine (control_sub hw (control_sub hw (sf α hn hp) bg) comm).of_eq ?_
  intro s x
  rw [Difference.error, expand_forcing e ν α (hf s) (hA s) (hz₀ s)]
  rfl

end
end Cusp.RowBound
