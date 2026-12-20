import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The coefficient of the time derivative in Sections 8 and 9

Represent a mixed derivative by a list of directions in order of application.
Every position in the list can act on either factor of a product. We keep
repeated positions distinct until the terms with one derivative on J are
collected. Their multiplicities will be the counts of the individual directions.

The first proof uses the first derivative rules on a class of regular fields.
The last section verifies those rules for directional derivatives of smooth
real functions on a real normed space. For a state column we can apply this
identity to each component.
-/

namespace Cusp.Commutator

variable {ι R : Type*}

/-- A split records the derivative lists on the first and second factor.
The parameter k is the minimum number of derivatives on the first factor.
The two branches assign the next derivative to the left and right respectively. -/
def splits : ℕ → List ι → List (List ι × List ι)
  | 0, [] => [([], [])]
  | _ + 1, [] => []
  | k, i :: l =>
      ((splits (k - 1) l).map fun s => (i :: s.1, s.2)) ++
      ((splits k l).map fun s => (s.1, i :: s.2))

/-- No derivative is lost. In particular, for k = 2 the second factor
receives at most the length of the original list minus two. -/
theorem order_of_split {k : ℕ} {l a b : List ι} (hs : (a, b) ∈ splits k l) :
    k ≤ a.length ∧ a.length + b.length = l.length := by
  induction l generalizing k a b with
  | nil =>
    cases k with
    | zero =>
      simp [splits] at hs
      simp [hs.1, hs.2]
    | succ k => simp [splits] at hs
  | cons i l ih =>
    rw [splits, List.mem_append] at hs
    rcases hs with hl | hr
    · obtain ⟨⟨u, v⟩, hu, he⟩ := List.mem_map.mp hl
      cases he
      obtain ⟨hk, heq⟩ := ih hu
      simp only [List.length_cons]
      omega
    · obtain ⟨⟨u, v⟩, hu, he⟩ := List.mem_map.mp hr
      cases he
      obtain ⟨hk, heq⟩ := ih hu
      simp only [List.length_cons]
      omega

/-- Each direction is conserved separately in a split. -/
theorem count_of_split [DecidableEq ι] {k : ℕ} {l a b : List ι}
    (hs : (a, b) ∈ splits k l) (t : ι) :
    a.count t + b.count t = l.count t := by
  induction l generalizing k a b with
  | nil =>
    cases k with
    | zero =>
      simp [splits] at hs
      simp [hs.1, hs.2]
    | succ k => simp [splits] at hs
  | cons i l ih =>
    rw [splits, List.mem_append] at hs
    rcases hs with hl | hr
    · obtain ⟨⟨u, v⟩, hu, he⟩ := List.mem_map.mp hl
      cases he
      have hc := ih hu
      simp only [List.count_cons]
      omega
    · obtain ⟨⟨u, v⟩, hu, he⟩ := List.mem_map.mp hr
      cases he
      have hc := ih hu
      simp only [List.count_cons]
      omega

/-- With Y = D t V the explicit remainder uses at most n - 1 derivatives
of V. Its time count across both factors is p + 1, including the initial
time derivative of V. -/
theorem remainder_orders [DecidableEq ι] {l a b : List ι} (hs : (a, b) ∈ splits 2 l)
    (t : ι) :
    2 ≤ a.length ∧ (t :: b).length ≤ l.length - 1 ∧
      a.count t + (t :: b).count t = l.count t + 1 := by
  obtain ⟨ha, hab⟩ := order_of_split hs
  have htime := count_of_split hs t
  rw [List.length_cons, List.count_cons_self]
  omega

/-- Apply the head direction first. -/
def mixed (D : ι → R → R) : List ι → R → R
  | [], f => f
  | i :: l, f => mixed D l (D i f)

variable [Ring R] {D : ι → R → R} {P : R → Prop}

/-- All hypotheses concern first derivatives and the interchange of two
directions. The regularity predicate restricts these rules to their domain. -/
structure Rules (D : ι → R → R) (P : R → Prop) : Prop where
  mul : ∀ {f g}, P f → P g → P (f * g)
  stable : ∀ i {f}, P f → P (D i f)
  map_add : ∀ i {f g}, P f → P g → D i (f + g) = D i f + D i g
  map_mul : ∀ i {f g}, P f → P g → D i (f * g) = D i f * g + f * D i g
  swap : ∀ i j {f}, P f → D i (D j f) = D j (D i f)

/-- Explicit sum of products with at least k derivatives on the coefficient. -/
def terms (D : ι → R → R) (k : ℕ) (l : List ι) (J Y : R) : R :=
  ((splits k l).map fun s => mixed D s.1 J * mixed D s.2 Y).sum

theorem terms_cons (k : ℕ) (i : ι) (l : List ι) (J Y : R) :
    terms D k (i :: l) J Y =
      terms D (k - 1) l (D i J) Y + terms D k l J (D i Y) := by
  simp [terms, splits, List.map_map, Function.comp_def, mixed]

theorem mixed_add (h : Rules D P) (l : List ι) {f g : R} (hf : P f) (hg : P g) :
    mixed D l (f + g) = mixed D l f + mixed D l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [mixed, h.map_add i hf hg, ih (h.stable i hf) (h.stable i hg), mixed, mixed]

/-- Iterated Leibniz rule, before collecting equal terms. -/
theorem leibniz (h : Rules D P) (l : List ι) {J Y : R} (hJ : P J) (hY : P Y) :
    mixed D l (J * Y) = terms D 0 l J Y := by
  induction l generalizing J Y with
  | nil => simp [mixed, terms, splits]
  | cons i l ih =>
    rw [mixed, h.map_mul i hJ hY, mixed_add h l (h.mul (h.stable i hJ) hY)
      (h.mul hJ (h.stable i hY)), ih (h.stable i hJ) hY, ih hJ (h.stable i hY), terms_cons]

/-- The term with no derivative on J has coefficient one. -/
theorem separate_principal (l : List ι) (J Y : R) :
    terms D 0 l J Y = J * mixed D l Y + terms D 1 l J Y := by
  induction l generalizing Y with
  | nil => simp [terms, splits, mixed]
  | cons i l ih =>
    rw [terms_cons, terms_cons, ih (D i Y), mixed]
    simp only [Nat.reduceSub]
    abel

theorem commute_mixed (h : Rules D P) (l : List ι) (i : ι) {V : R} (hV : P V) :
    mixed D l (D i V) = D i (mixed D l V) := by
  induction l generalizing V with
  | nil => rfl
  | cons j l ih =>
    rw [mixed, h.swap j i hV, ih (h.stable j hV), mixed]

section FiniteDirections

variable [DecidableEq ι]

/-- Removing one occurrence of i and supplying that derivative on V
gives exactly the original mixed derivative. -/
theorem restore (h : Rules D P) {l : List ι} {i : ι} (hi : i ∈ l)
    {V : R} (hV : P V) :
    mixed D (l.erase i) (D i V) = mixed D l V := by
  induction l generalizing V with
  | nil => simp at hi
  | cons j l ih =>
    by_cases hj : j = i
    · subst j
      rw [List.erase_cons_head, mixed]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      rw [List.erase_cons_tail (not_beq_of_ne hj), mixed, h.swap j i hV, mixed]
      exact ih hil (h.stable j hV)

/-- The candidate contribution of one fixed direction. We now prove that
each occurrence adds exactly one summand, including the first occurrence. -/
def oneDirection (D : ι → R → R) (l : List ι) (J Y : R) (i : ι) : R :=
  l.count i • (D i J * mixed D (l.erase i) Y)

theorem oneDirection_cons (h : Rules D P) (i j : ι) (l : List ι) (J : R)
    {Y : R} (hY : P Y) :
    oneDirection D (j :: l) J Y i =
      (if j = i then D j J * mixed D l Y else 0) + oneDirection D l J (D j Y) i := by
  unfold oneDirection
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl, List.count_cons_self, List.erase_cons_head, add_smul, one_smul]
    by_cases hi : i ∈ l
    · rw [restore h hi hY, add_comm]
    · simp [List.count_eq_zero_of_not_mem hi]
  · rw [if_neg hj, zero_add, List.count_cons_of_ne hj,
      List.erase_cons_tail (not_beq_of_ne hj), mixed]

variable [Fintype ι]

/-- Collect all assignments with one derivative on J. This derives the
multiplicities from the iterated product rule for arbitrary mixed orders. -/
theorem separate_single (h : Rules D P) (l : List ι) (J : R) {Y : R} (hY : P Y) :
    terms D 1 l J Y = (∑ i, oneDirection D l J Y i) + terms D 2 l J Y := by
  induction l generalizing Y with
  | nil => simp [terms, splits, oneDirection]
  | cons j l ih =>
    have hs : (∑ i, oneDirection D (j :: l) J Y i) =
        D j J * mixed D l Y + ∑ i, oneDirection D l J (D j Y) i := by
      simp only [oneDirection_cons h _ j l J hY, Finset.sum_add_distrib]
      simp
    rw [hs, terms_cons, terms_cons, ih (h.stable j hY)]
    simp only [Nat.reduceSub]
    rw [separate_principal]
    abel

/-- Exactly one spatial derivative lands on J. The inner list corresponds
to α - eᵢ, and applying it to the time derivative of V adds eₜ. -/
def spatial (D : ι → R → R) (t : ι) (l : List ι) (J V : R) : R :=
  ∑ i ∈ Finset.univ.erase t, oneDirection D l J (D t V) i

/-- The remaining sum contains only spatial singletons and products with
at least two derivatives on J. In the latter the order on V is at most
the length of l minus one, by order_of_split. -/
theorem time_product (h : Rules D P) (t : ι) (l : List ι)
    {J V : R} (hJ : P J) (hV : P V) :
    mixed D l (J * D t V) =
      J * D t (mixed D l V) + l.count t • (D t J * mixed D l V)
      + spatial D t l J V + terms D 2 l J (D t V) := by
  have ht : oneDirection D l J (D t V) t = l.count t • (D t J * mixed D l V) := by
    unfold oneDirection
    by_cases hm : t ∈ l
    · rw [restore h hm hV]
    · simp [List.count_eq_zero_of_not_mem hm]
  rw [leibniz h l hJ (h.stable t hV), separate_principal, commute_mixed h l t hV,
    separate_single h l J (h.stable t hV),
    ← Finset.add_sum_erase Finset.univ (oneDirection D l J (D t V)) (Finset.mem_univ t), ht]
  unfold spatial
  abel

/-- The sign in the v row of Section 8 comes from moving the differentiated
coefficient to the right. No division by the time count is needed. -/
theorem time_commutator (h : Rules D P) (t : ι) (l : List ι)
    {J V : R} (hJ : P J) (hV : P V) :
    J * D t (mixed D l V) - mixed D l (J * D t V) =
      -(l.count t • (D t J * mixed D l V))
      - spatial D t l J V - terms D 2 l J (D t V) := by
  rw [time_product h t l hJ hV]
  abel

/-- At time count zero the commutator still has its spatial part. -/
theorem zero_time (h : Rules D P) (t : ι) (l : List ι)
    {J V : R} (hJ : P J) (hV : P V) (hp : l.count t = 0) :
    J * D t (mixed D l V) - mixed D l (J * D t V) =
      -spatial D t l J V - terms D 2 l J (D t V) := by
  rw [time_commutator h t l hJ hV, hp, zero_smul, neg_zero, zero_sub]

/-- One time derivative gives coefficient one even in the presence of
arbitrarily many spatial derivatives. -/
theorem one_time (h : Rules D P) (t : ι) (l : List ι)
    {J V : R} (hJ : P J) (hV : P V) (hp : l.count t = 1) :
    J * D t (mixed D l V) - mixed D l (J * D t V) =
      -(D t J * mixed D l V) - spatial D t l J V - terms D 2 l J (D t V) := by
  rw [time_commutator h t l hJ hV, hp, one_smul]

end FiniteDirections

section Smooth

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking e to be the coordinate vectors gives the partial derivatives
in t, a and the transverse directions in a coordinate chart. -/
noncomputable def directional (e : ι → E) (i : ι) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (e i)

theorem directional_twice (e : ι → E) (i j : ι) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    directional e i (directional e j f) x =
      fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hf).2).1
  unfold directional
  rw [fderiv_clm_apply (hd x) (differentiableAt_const (e j))]
  simp

/-- Smoothness supplies the product rule and symmetry of the second derivative.
In particular, commutation of the chosen directions is proved here. -/
theorem smooth_rules (e : ι → E) :
    Rules (directional e) (ContDiff ℝ ∞) := by
  constructor
  · intro f g hf hg
    exact hf.mul hg
  · intro i f hf
    exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  · intro i f g hf hg
    funext x
    unfold directional
    rw [fderiv_add' ((contDiff_infty_iff_fderiv.mp hf).1 x)
      ((contDiff_infty_iff_fderiv.mp hg).1 x)]
    rfl
  · intro i f g hf hg
    funext x
    change fderiv ℝ (fun y => f y * g y) x (e i) =
      fderiv ℝ f x (e i) * g x + f x * fderiv ℝ g x (e i)
    rw [fderiv_mul ((contDiff_infty_iff_fderiv.mp hf).1 x)
      ((contDiff_infty_iff_fderiv.mp hg).1 x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · intro i j f hf
    funext x
    rw [directional_twice e i j hf, directional_twice e j i hf]
    obtain ⟨h₁, hd⟩ := contDiff_infty_iff_fderiv.mp hf
    have h₂ := (contDiff_infty_iff_fderiv.mp hd).1
    exact second_derivative_symmetric (fun y => (h₁ y).hasFDerivAt)
      (h₂ x).hasFDerivAt (e i) (e j)

/-- Pointwise identity for ordinary smooth fields. The count is cast to a
real number in the term that will be paired with twice the state column in
Section 9. There is no dimension-dependent multiplier in that term. -/
theorem smooth_time_commutator [DecidableEq ι] [Fintype ι] (e : ι → E) (t : ι) (l : List ι)
    {J V : E → ℝ} (hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) (x : E) :
    J x * directional e t (mixed (directional e) l V) x -
      mixed (directional e) l (J * directional e t V) x =
      -(l.count t : ℝ) * directional e t J x * mixed (directional e) l V x
      - spatial (directional e) t l J V x
      - terms (directional e) 2 l J (directional e t V) x := by
  have h := congrFun (time_commutator (smooth_rules e) t l hJ hV) x
  simpa only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul,
    neg_mul, mul_assoc] using h

end Smooth

end Cusp.Commutator
