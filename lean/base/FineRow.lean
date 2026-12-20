import Rough

/-!
# Three contributions to the last-order source in Section 8

The coefficient endpoint and the one-hit terms have to be extracted
separately. When N ≥ 2 these assignments are disjoint. The remaining
products involve only lower orders of the perturbation. A derivative of
order N + 1 can still occur on the fixed reference.
-/

namespace Cusp.FineRow

noncomputable section
open MeasureTheory Slice Composition Selection Commutator
open scoped ContDiff

variable {ι τ E F T Ω : Type*}

section Assignments

variable {R : Type*} [Ring R] (D : ι → R → R)

/-- Keep only the assignments where the second factor is also hit.
The two uses below have k = 0 for the reference and k = 2 for the
state difference. Keeping the list preserves repeated positions. -/
def interior (k : ℕ) (α : List ι) (A Y : R) : R :=
  ((splits k α).map fun s => if s.2.length = 0 then 0
    else mixed D s.1 A * mixed D s.2 Y).sum

theorem interior_cons (k : ℕ) (i : ι) (α : List ι) (A Y : R) :
    interior D k (i :: α) A Y =
      interior D (k - 1) α (D i A) Y + terms D k α A (D i Y) := by
  simp [interior, terms, splits, List.map_map, Function.comp_def, mixed]

/-- Exactly one assignment puts every derivative on A, even when some
directions repeat. The hypothesis ensures this assignment is present. -/
theorem extract (k : ℕ) (α : List ι) (A Y : R) (hk : k ≤ α.length) :
    terms D k α A Y = mixed D α A * Y + interior D k α A Y := by
  induction α generalizing k A Y with
  | nil =>
    have h : k = 0 := by simpa using hk
    subst k
    simp [interior, terms, splits, mixed]
  | cons i α ih =>
    rw [List.length_cons] at hk
    rw [terms_cons, interior_cons, ih _ _ _ (by omega), mixed, add_assoc]

end Assignments

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype τ]

/-- All derivatives land on the source or on one coefficient. -/
def high (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (q r : E → F) :=
  Chain.mixed e α ((f ∘ q) - (f ∘ r)) -
    Difference.coefficientPart e ν α (entries A q) (entries A r) (components Z q) (components Z r)

/-- All other assignments except the single derivative on the actual
coefficient. The sign is that of the right hand side of (comm). -/
def rest (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (q r : E → F) :=
  -((∑ j, interior (directional e) 0 α ((entries A q - entries A r) j)
      (directional e (ν j) (components Z r j))) +
    ∑ j, interior (directional e) 2 α (entries A q j)
      (directional e (ν j) ((components Z q - components Z r) j)))

section Single

variable [DecidableEq ι] [Fintype ι]

/-- Each direction i occurs with multiplicity α.count i. The minus
sign comes from moving the differentiated coefficient to the right. -/
def single (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (q r : E → F) :=
  -(∑ j, ∑ i, oneDirection (directional e) α (entries A q j)
    (directional e (ν j) ((components Z q - components Z r) j)) i)

theorem source_split (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (q r : E → F)
    (h₂ : 2 ≤ α.length) (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    source e ν α A Z f q r =
      high e ν α A Z f q r + single e ν α A Z q r + rest e ν α A Z q r := by
  have hv (j : τ) : ContDiff ℝ ∞ ((components Z q - components Z r) j) :=
    ((Z j).contDiff.comp hq).sub ((Z j).contDiff.comp hr)
  have h₁ (j : τ) := separate_single (smooth_rules e) α (entries A q j)
    ((smooth_rules e).stable (ν j) (hv j))
  have he := RowBound.expand_forcing e ν α (A := entries A q) (A₀ := entries A r)
    (z₀ := components Z r) (f := f ∘ q) (f₀ := f ∘ r)
    ((hf.comp hq).sub (hf.comp hr)) (fun j => ((hA j).comp hq).sub ((hA j).comp hr))
    (fun j => (Z j).contDiff.comp hr)
  rw [source, Difference.error, he]
  unfold Difference.commutator high Difference.coefficientPart single rest
  simp only [h₁, extract (directional e) 0 α _ _ (Nat.zero_le _),
    extract (directional e) 2 α _ _ h₂, Finset.sum_add_distrib]
  simp only [Pi.sub_apply]
  abel

end Single

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

/-- The second word b must be nonempty, independently of the initial
direction d of the derivative already present in the equation. -/
theorem control_interior {m : Measure Ω} [IsFiniteMeasure m]
    {P : Family T Ω} {w : T → ℝ} (e : ι → E) (X : T → Ω → E)
    (k : ℕ) (α : List ι) (d : ι) (B Y : T → E → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : ∀ a b, (a,b) ∈ splits k α → 0 < b.length → Control m P w (fun s x =>
      Chain.mixed e a (B s) (X s x) * Chain.mixed e (d :: b) (Y s) (X s x))) :
    Control m P w (fun s x => interior (directional e) k α (B s)
      (directional e d (Y s)) (X s x)) := by
  unfold interior
  generalize hl : splits k α = l at *
  clear hl
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Pi.zero_apply]
    exact Control.zero m P w
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    have tail := ih fun i j hij => h i j (List.mem_cons_of_mem _ hij)
    by_cases hb : b.length = 0
    · simp only [List.map_cons, List.sum_cons, if_pos hb, zero_add]
      exact tail
    · simp only [List.map_cons, List.sum_cons, if_neg hb, Pi.add_apply, Pi.mul_apply]
      exact (h a b List.mem_cons_self (Nat.pos_of_ne_zero hb)).add tail hw

variable [DecidableEq ι] [Fintype ι]

/-- The gain μ^(1/10) for the source after removing the two explicit
contributions. The first input product uses the fixed reference.
The second has both orders strictly below N. -/
theorem control (m : Measure Ω) [IsFiniteMeasure m] (P : Slice.Family T Ω)
    (d N : ℕ) (e : ι → E) (t : ι) (X : T → Ω → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (q r : T → E → F)
    (hn : α.length = N) (h₂ : 2 ≤ N) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hf : ContDiff ℝ ∞ f) (hq : ∀ s, ContDiff ℝ ∞ (q s)) (hr : ∀ s, ContDiff ℝ ∞ (r s))
    (bg : ∀ j (a b : List ι), a.length < N → b.length ≤ N+1 → a.count t ≤ α.count t →
      Control m (flat P) (adjusted P d N (α.count t) (1/10))
        (fun s x => Chain.mixed e a ((A j ∘ q s) - (A j ∘ r s)) (X s x) *
          Chain.mixed e b (Z j ∘ r s) (X s x)))
    (prod : ∀ j (a b : List ι), a.length < N → b.length < N →
      a.length + b.length ≤ N+1 → a.count t + b.count t ≤ α.count t + 1 →
      Control m (flat P) (adjusted P d N (α.count t) (1/10))
        (fun s x => Chain.mixed e a (A j ∘ q s) (X s x) *
          Chain.mixed e b ((Z j ∘ q s) - (Z j ∘ r s)) (X s x))) :
    Control m (flat P) (adjusted P d N (α.count t) (1/10))
      (fun s x => source e ν α A Z f (q s) (r s) (X s x) -
        high e ν α A Z f (q s) (r s) (X s x) - single e ν α A Z (q s) (r s) (X s x)) := by
  let w := adjusted P d N (α.count t) (1/10)
  have hw (s : T) : 0 ≤ w s := (adjusted_pos P d N (α.count t) (1/10) s).le
  let B := fun j s => interior (directional e) 0 α ((entries A (q s) - entries A (r s)) j)
    (directional e (ν j) (components Z (r s) j))
  let Y := fun j s => interior (directional e) 2 α (entries A (q s) j)
    (directional e (ν j) ((components Z (q s) - components Z (r s)) j))
  have hB : Control m (flat P) w (fun s x => (∑ j, B j s) (X s x)) := by
    refine RowBound.control_row X B hw ?_
    intro j
    refine control_interior e X 0 α (ν j) (fun s => (A j ∘ q s) - (A j ∘ r s))
      (fun s => Z j ∘ r s) hw ?_
    intro a b hab hb
    have ho := (order_of_split hab).2
    have ht := count_of_split hab t
    exact bg j a (ν j :: b) (by omega) (by rw [List.length_cons]; omega) (by omega)
  have hY : Control m (flat P) w (fun s x => (∑ j, Y j s) (X s x)) := by
    refine RowBound.control_row X Y hw ?_
    intro j
    refine control_interior e X 2 α (ν j) (fun s => A j ∘ q s)
      (fun s => (Z j ∘ q s) - (Z j ∘ r s)) hw ?_
    intro a b hab hb
    obtain ⟨ha, ho⟩ := order_of_split hab
    have ht := count_of_split hab t
    refine prod j a (ν j :: b) (by omega) (by rw [List.length_cons]; omega)
      (by rw [List.length_cons]; omega) ?_
    by_cases hd : ν j = t
    · rw [hd, List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne hd]
      omega
  refine (hB.add hY hw).mono ?_
  intro s x
  rw [source_split e ν α A Z f (q s) (r s) (by omega) hA hf (hq s) (hr s),
    Pi.add_apply, Pi.add_apply]
  rw [show high e ν α A Z f (q s) (r s) (X s x) + single e ν α A Z (q s) (r s) (X s x) +
      rest e ν α A Z (q s) (r s) (X s x) - high e ν α A Z f (q s) (r s) (X s x) -
      single e ν α A Z (q s) (r s) (X s x) = rest e ν α A Z (q s) (r s) (X s x) by abel]
  rw [rest, Pi.neg_apply, Pi.add_apply, norm_neg]

end
end Cusp.FineRow
