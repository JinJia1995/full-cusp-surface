import Commutator
import Mathlib.Data.Fintype.Prod

/-!
# Subtraction and commutation in Sections 4 and 8

An entry of the finite sum in a row specifies its own direction and
scalar component. The same direction or component can occur several times.
The equations need only hold near the point where we differentiate them.
We use the mixed derivatives and the ordered product splits of Commutator.
-/

namespace Cusp.Difference

noncomputable section
open Cusp.Commutator Filter
open scoped ContDiff Topology

variable {ι τ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Field (E : Type*) := E → ℝ

variable (v : ι → E)

/-- Only the germ of the equation is differentiated. -/
theorem mixed_congr (l : List ι) {f g : Field E} {x : E} (h : f =ᶠ[𝓝 x] g) :
    mixed (directional v) l f =ᶠ[𝓝 x] mixed (directional v) l g := by
  induction l generalizing f g with
  | nil => exact h
  | cons i l ih =>
    apply ih
    exact (h.fderiv (𝕜 := ℝ)).mono fun _ he =>
      congrArg (fun L : E →L[ℝ] ℝ => L (v i)) he

theorem mixed_sub (l : List ι) {f g : Field E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixed (directional v) l (f - g) =
      mixed (directional v) l f - mixed (directional v) l g := by
  apply eq_sub_of_add_eq
  have hd : ContDiff ℝ ∞ (f - g) := hf.sub hg
  rw [← mixed_add (smooth_rules v) l hd hg, sub_add_cancel]

theorem smooth_sum (s : Finset τ) {f : τ → Field E} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact contDiff_const
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

theorem mixed_sum (l : List ι) (s : Finset τ) {f : τ → Field E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    mixed (directional v) l (∑ i ∈ s, f i) =
      ∑ i ∈ s, mixed (directional v) l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have hz : ContDiff ℝ ∞ (0 : Field E) := contDiff_const
    simpa only [sub_self] using mixed_sub v l hz hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mixed_add (smooth_rules v) l (hf i) (smooth_sum s hf), ih]

variable (ν : τ → ι) [Fintype τ]

/-- Each term is one matrix entry times the derivative of one component. -/
def row (A z : τ → Field E) : Field E :=
  ∑ j, A j * directional v (ν j) (z j)

/-- D^α Δz component by component. -/
def column (l : List ι) (z : τ → Field E) := fun j => mixed (directional v) l (z j)

/-- The product with the fixed reference remains inside the derivative. -/
def forcing (A A₀ z₀ : τ → Field E) (f f₀ : Field E) : Field E :=
  (f - f₀) - row v ν (A - A₀) z₀

/-- The positive-order splits keep the Leibniz multiplicities even when a
coordinate direction is repeated. Each copy has a separate list position. -/
def commutator (l : List ι) (A z : τ → Field E) : Field E :=
  ∑ j, terms (directional v) 1 l (A j) (directional v (ν j) (z j))

def error (l : List ι) (A A₀ z z₀ : τ → Field E) (f f₀ : Field E) : Field E :=
  mixed (directional v) l (forcing v ν A A₀ z₀ f f₀) - commutator v ν l A (z - z₀)

variable {A A₀ z z₀ : τ → Field E} {f f₀ : Field E} {x : E}

/-- Subtraction places the actual coefficient on the principal derivative
of the difference and the coefficient difference on the fixed reference. -/
theorem subtract (hz : ∀ j, ContDiff ℝ ∞ (z j)) (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j))
    (h : row v ν A z =ᶠ[𝓝 x] f) (h₀ : row v ν A₀ z₀ =ᶠ[𝓝 x] f₀) :
    row v ν A (z - z₀) =ᶠ[𝓝 x] forcing v ν A A₀ z₀ f f₀ := by
  have hd (j : τ) : directional v (ν j) ((z - z₀) j) =
      directional v (ν j) (z j) - directional v (ν j) (z₀ j) :=
    mixed_sub v [ν j] (hz j) (hz₀ j)
  have he : row v ν A (z - z₀) = row v ν A z - row v ν A₀ z₀ -
      row v ν (A - A₀) z₀ := by
    unfold row
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hd, Pi.sub_apply, sub_mul, mul_sub]; abel
  rw [he]
  exact (h.sub h₀).sub EventuallyEq.rfl

/-- Commute through the entire row, leaving its principal coefficient intact. -/
theorem differentiate_row (l : List ι) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hz : ∀ j, ContDiff ℝ ∞ (z j)) :
    mixed (directional v) l (row v ν A z) =
      row v ν A (column v l z) + commutator v ν l A z := by
  have hs (j : τ) := (hA j).mul ((smooth_rules v).stable (ν j) (hz j))
  unfold row commutator column
  rw [mixed_sum v l Finset.univ (f := fun j => A j * directional v (ν j) (z j)) hs,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [leibniz (smooth_rules v) l (hA j) ((smooth_rules v).stable _ (hz j)),
      separate_principal, commute_mixed (smooth_rules v) l (ν j) (hz j)]

/-- Formula (comm) at any order. Both input equations are undifferentiated.
The source and reference coefficient need no extra regularity for this step. -/
theorem commuted (l : List ι) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hz : ∀ j, ContDiff ℝ ∞ (z j)) (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j))
    (h : row v ν A z =ᶠ[𝓝 x] f) (h₀ : row v ν A₀ z₀ =ᶠ[𝓝 x] f₀) :
    row v ν A (column v l (z - z₀)) x = error v ν l A A₀ z z₀ f f₀ x := by
  have he := (mixed_congr v l (subtract v ν hz hz₀ h h₀)).eq_of_nhds
  have hd (j : τ) : ContDiff ℝ ∞ ((z - z₀) j) := (hz j).sub (hz₀ j)
  rw [differentiate_row v ν l hA hd, Pi.add_apply] at he
  exact eq_sub_of_add_eq he

/-- At n = 0 there is no commutator, but the reference forcing remains. -/
theorem zero_order (A A₀ z z₀ : τ → Field E) (f f₀ : Field E) :
    error v ν [] A A₀ z z₀ f f₀ = (f - f₀) - row v ν (A - A₀) z₀ := by
  simp [error, forcing, commutator, mixed, terms, splits]

/-! ## Endpoints of the product rule

For a positive order i :: l, fix the first derivative. In the first
summand of interior it hits A, while at least one derivative in l
hits Y. In the second it hits Y, while at least one derivative in l
hits A. This partitions the assignments that differentiate both factors.
-/

def interior (i : ι) (l : List ι) (A Y : Field E) :=
  terms (directional v) 1 l Y (directional v i A) +
  terms (directional v) 1 l A (directional v i Y)

theorem endpoint (i : ι) (l : List ι) {a Y : Field E}
    (ha : ContDiff ℝ ∞ a) (hY : ContDiff ℝ ∞ Y) :
    terms (directional v) 1 (i :: l) a Y =
      mixed (directional v) (i :: l) a * Y + interior v i l a Y := by
  have hi := (smooth_rules v).stable i ha
  rw [terms_cons, show (1 : ℕ) - 1 = 0 from rfl, ← leibniz (smooth_rules v) l hi hY,
    mul_comm (directional v i a) Y, leibniz (smooth_rules v) l hY hi, separate_principal,
    mul_comm Y, mixed, interior, add_assoc]

theorem both_endpoints (i : ι) (l : List ι) {a Y : Field E}
    (ha : ContDiff ℝ ∞ a) (hY : ContDiff ℝ ∞ Y) :
    mixed (directional v) (i :: l) (a * Y) =
      a * mixed (directional v) (i :: l) Y +
      mixed (directional v) (i :: l) a * Y + interior v i l a Y := by
  rw [leibniz (smooth_rules v) _ ha hY, separate_principal, endpoint v i l ha hY, add_assoc]

/-- In a commutator, the state order includes the original derivative ν.
Only this direction can increase the time count. -/
theorem commutator_orders [DecidableEq ι] {l a b : List ι}
    (hs : (a,b) ∈ splits 1 l) (t d : ι) :
    1 ≤ a.length ∧ a.length ≤ l.length ∧ (d :: b).length ≤ l.length ∧
    a.count t + (d :: b).count t = l.count t + (if d = t then 1 else 0) := by
  obtain ⟨ha, he⟩ := order_of_split hs
  have hc := count_of_split hs t
  by_cases hd : d = t
  · subst d
    simp only [List.count_cons_self, if_true, List.length_cons]
    omega
  · rw [List.count_cons_of_ne hd, if_neg hd, List.length_cons]
    omega

/-- Before the derivative ν is added, both orders in an interior term
are strictly below the length of the full list i :: l. -/
theorem interior_orders {l a b : List ι} (hs : (a,b) ∈ splits 1 l) (i : ι) :
    0 < a.length ∧ a.length < (i :: l).length ∧
    0 < (i :: b).length ∧ (i :: b).length < (i :: l).length := by
  obtain ⟨ha, he⟩ := order_of_split hs
  simp only [List.length_cons]
  omega

/-- For 2 ≤ |γ| < n both orders are at most n − 1 even after adding ν. -/
theorem middle_orders {l a b : List ι} (hs : (a,b) ∈ splits 1 l)
    (h₂ : 2 ≤ a.length) (ht : a.length < l.length) (d : ι) :
    a.length ≤ l.length - 1 ∧ (d :: b).length ≤ l.length - 1 := by
  obtain ⟨_, he⟩ := order_of_split hs
  rw [List.length_cons]
  omega

/-- The two terms with the full order on a coefficient. They occur once
each, with different first derivatives of the state. -/
def coefficientPart (l : List ι) (A A₀ z z₀ : τ → Field E) : Field E :=
  ∑ j, (mixed (directional v) l ((A - A₀) j) * directional v (ν j) (z₀ j) +
    mixed (directional v) l (A j) * directional v (ν j) ((z - z₀) j))

/-- Positive orders on both factors in the two kinds of products. -/
def middlePart (i : ι) (l : List ι) (A A₀ z z₀ : τ → Field E) : Field E :=
  ∑ j, (interior v i l ((A - A₀) j) (directional v (ν j) (z₀ j)) +
    interior v i l (A j) (directional v (ν j) ((z - z₀) j)))

/-- The only derivative of order n + 1 belongs to the fixed reference.
Its coefficient is ΔA of order zero. The formula holds also when n = 1,
in which case the two interior sums are empty. -/
theorem positive_order (i : ι) (l : List ι) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hA₀ : ∀ j, ContDiff ℝ ∞ (A₀ j)) (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j)) (hf : ContDiff ℝ ∞ f) (hf₀ : ContDiff ℝ ∞ f₀) :
    error v ν (i :: l) A A₀ z z₀ f f₀ =
      mixed (directional v) (i :: l) (f - f₀) -
      (coefficientPart v ν (i :: l) A A₀ z z₀ +
       row v ν (A - A₀) (column v (i :: l) z₀) + middlePart v ν i l A A₀ z z₀) := by
  have hd (j : τ) : ContDiff ℝ ∞ ((A - A₀) j) := (hA j).sub (hA₀ j)
  have hu (j : τ) : ContDiff ℝ ∞ ((z - z₀) j) := (hz j).sub (hz₀ j)
  have hr (j : τ) := (smooth_rules v).stable (ν j) (hz₀ j)
  have hs (j : τ) : ContDiff ℝ ∞ ((A - A₀) j * directional v (ν j) (z₀ j)) :=
    (hd j).mul (hr j)
  have hm : ContDiff ℝ ∞ (row v ν (A - A₀) z₀) :=
    smooth_sum (f := fun j => (A - A₀) j * directional v (ν j) (z₀ j)) Finset.univ hs
  have hfg : ContDiff ℝ ∞ (f - f₀) := hf.sub hf₀
  rw [error, forcing, mixed_sub v _ hfg hm, ← sub_add_eq_sub_sub]
  refine congrArg (mixed (directional v) (i :: l) (f - f₀) - ·) ?_
  unfold row commutator coefficientPart column middlePart
  rw [mixed_sum v _ Finset.univ
    (f := fun j => (A - A₀) j * directional v (ν j) (z₀ j)) hs,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [both_endpoints v i l (hd j) (hr j), commute_mixed (smooth_rules v) _ (ν j) (hz₀ j),
    endpoint v i l (hA j) ((smooth_rules v).stable (ν j) (hu j))]
  abel

/-- The source and two coefficient terms at order n, in scalar components.
This is the input to the linearization in Section 8. In particular the
second sum multiplies the full coefficient by the derivative difference. -/
theorem collected_eq (l : List ι) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hA₀ : ∀ j, ContDiff ℝ ∞ (A₀ j)) (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (hz₀ : ∀ j, ContDiff ℝ ∞ (z₀ j)) (hf : ContDiff ℝ ∞ f) (hf₀ : ContDiff ℝ ∞ f₀)
    (x : E) :
    mixed (directional v) l (f - f₀) x - coefficientPart v ν l A A₀ z z₀ x =
      mixed (directional v) l f x - mixed (directional v) l f₀ x -
      (∑ j, (mixed (directional v) l (A j) x - mixed (directional v) l (A₀ j) x) *
        directional v (ν j) (z₀ j) x) -
      ∑ j, mixed (directional v) l (A j) x *
        (directional v (ν j) (z j) x - directional v (ν j) (z₀ j) x) := by
  have hda (j : τ) : mixed (directional v) l (A j - A₀ j) =
      mixed (directional v) l (A j) - mixed (directional v) l (A₀ j) :=
    mixed_sub v l (hA j) (hA₀ j)
  have hdz (j : τ) : directional v (ν j) (z j - z₀ j) =
      directional v (ν j) (z j) - directional v (ν j) (z₀ j) :=
    mixed_sub v [ν j] (hz j) (hz₀ j)
  simp only [coefficientPart, mixed_sub v l hf hf₀, hda, hdz, Finset.sum_apply,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_add_distrib, sub_add_eq_sub_sub]

/-- The split notation matches the printed order ∂ν∂^(α−γ) exactly. -/
theorem commute_terms (l : List ι) (d : ι) (a : Field E) {w : Field E}
    (hw : ContDiff ℝ ∞ w) :
    terms (directional v) 1 l a (directional v d w) =
      ((splits 1 l).map fun s =>
        mixed (directional v) s.1 a * directional v d (mixed (directional v) s.2 w)).sum := by
  simp only [terms, fun b => commute_mixed (smooth_rules v) b d hw]

/-! ## A finite matrix system -/

variable {κ ρ : Type*} [Fintype ι] [Fintype κ]

/-- The row index is r, the direction index is i and the column index is k.
Taking the product index (i,k) implements both contractions at once. -/
def system (M : ρ → ι → κ → Field E) (w : κ → Field E) (r : ρ) : Field E :=
  row v (fun j : ι × κ => j.1) (fun j => M r j.1 j.2) (fun j => w j.2)

/-- One equation for the entire output vector. Each entry uses exactly
the same fixed reference and mixed derivative list. -/
theorem matrix_commuted (l : List ι) {M M₀ : ρ → ι → κ → Field E}
    {w w₀ : κ → Field E} {b b₀ : ρ → Field E}
    (hM : ∀ r i k, ContDiff ℝ ∞ (M r i k))
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hw₀ : ∀ k, ContDiff ℝ ∞ (w₀ k))
    (h : ∀ r, system v M w r =ᶠ[𝓝 x] b r)
    (h₀ : ∀ r, system v M₀ w₀ r =ᶠ[𝓝 x] b₀ r) :
    (fun r => system v M (column v l (w - w₀)) r x) =
      fun r => error v (fun j : ι × κ => j.1) l
        (fun j => M r j.1 j.2) (fun j => M₀ r j.1 j.2)
        (fun j => w j.2) (fun j => w₀ j.2) (b r) (b₀ r) x := by
  funext r
  exact commuted v (fun j : ι × κ => j.1) (A := fun j => M r j.1 j.2)
    (A₀ := fun j => M₀ r j.1 j.2) (z := fun j => w j.2) (z₀ := fun j => w₀ j.2)
    l (fun j => hM r j.1 j.2) (fun j => hw j.2) (fun j => hw₀ j.2) (h r) (h₀ r)

end
end Cusp.Difference
