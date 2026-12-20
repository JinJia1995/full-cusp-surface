import Commutator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.WellFounded

/-!
# Mixed derivatives of a composition in Sections 7 and 8

Each slot of the derivative is labelled by a coordinate direction. The
ordered partitions in the Fréchet chain rule partition the slots, so two
occurrences of the same direction are still distinct. Extracting the
unique one-block partition gives the coefficient of the highest derivative.
-/

namespace Cusp.Chain
open scoped ContDiff
noncomputable section

variable {ι E F G : Type*} {n : ℕ}

/-! ## Slots and the direction count -/

/-- The first direction applied in a list is the last slot of the
corresponding iterated Fréchet derivative. -/
def slots : (α : List ι) → Fin α.length → ι
  | [] => Fin.elim0
  | i :: α => Fin.snoc (α := fun _ => ι) (slots α) i

def unpack : {m : ℕ} → (Fin m → ι) → List ι
  | 0, _ => []
  | m + 1, v => v (Fin.last m) :: unpack (Fin.init v)

theorem unpack_slots (α : List ι) : unpack (slots α) = α := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    change slots (i :: α) (Fin.last α.length) :: unpack (Fin.init (slots (i :: α))) = _
    rw [slots, Fin.snoc_last, Fin.init_snoc, ih]

theorem length_unpack (v : Fin n → ι) : (unpack v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unpack, List.length_cons, ih]

theorem count_unpack [DecidableEq ι] (v : Fin n → ι) (t : ι) :
    (unpack v).count t = ∑ j, if v j = t then 1 else 0 := by
  induction n with
  | zero => simp [unpack]
  | succ n ih =>
    rw [unpack, List.count_cons, ih, Fin.sum_univ_castSucc]
    simp only [Fin.init, beq_iff_eq]

def block (α : List ι) (c : OrderedFinpartition α.length) (i : Fin c.length) :=
  unpack (slots α ∘ c.emb i)

theorem block_length (α : List ι) (c : OrderedFinpartition α.length) (i : Fin c.length) :
    (block α c i).length = c.partSize i := length_unpack _

theorem block_pos (α : List ι) (c : OrderedFinpartition α.length) (i : Fin c.length) :
    0 < (block α c i).length := by
  rw [block_length]
  exact c.partSize_pos i

theorem sizes_sum (c : OrderedFinpartition n) : (∑ i, c.partSize i) = n := by
  simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))

theorem sum_length (α : List ι) (c : OrderedFinpartition α.length) :
    (∑ i, (block α c i).length) = α.length := by
  simp only [block_length, sizes_sum]

theorem sum_count [DecidableEq ι] (α : List ι) (c : OrderedFinpartition α.length) (t : ι) :
    (∑ i, (block α c i).count t) = α.count t := by
  have hs := count_unpack (slots α) t
  rw [unpack_slots] at hs
  rw [hs]
  simp only [block, count_unpack, Function.comp_apply]
  exact c.sum_sigma_eq_sum (fun j => if slots α j = t then 1 else 0)

/-- All derivatives assigned to the same factor. -/
def single (h : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := h
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ hne := (hne (Subsingleton.elim _ _)).elim
  cover j := ⟨0, j, rfl⟩

theorem single_unique (h : 0 < n) (c : OrderedFinpartition n) (hc : c.length = 1) :
    c = single h := by
  have hs := sizes_sum c
  rcases c with ⟨m, p, hp, v, hv, hm, hd, ht⟩
  change m = 1 at hc
  subst m
  change (∑ i, p i) = n at hs
  rw [Fin.sum_univ_one] at hs
  have hp' : p = fun _ => n := by
    funext i
    rw [Subsingleton.elim i 0]
    exact hs
  subst p
  have hv' : v = fun _ => id := by
    funext i
    exact le_antisymm (hv i).le_id (hv i).id_le
  subst v
  rfl

def rest (h : 0 < n) := Finset.univ.erase (single h)

/-- The remaining partitions all have at least two positive blocks.
No block can then exhaust the full derivative order. -/
theorem rest_orders (α : List ι) (ha : 0 < α.length) {c : OrderedFinpartition α.length}
    (hc : c ∈ rest ha) :
    2 ≤ c.length ∧ ∀ i, 0 < (block α c i).length ∧ (block α c i).length ≤ α.length - 1 := by
  have hm : 2 ≤ c.length := by
    have h₁ := c.length_pos ha
    have h₂ : c.length ≠ 1 := fun he => (Finset.mem_erase.mp hc).1 (single_unique ha c he)
    omega
  refine ⟨hm, fun i => ⟨block_pos α c i, ?_⟩⟩
  letI : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨j, hj⟩ := exists_ne i
  have he := Finset.add_sum_erase Finset.univ (fun k => (block α c k).length)
    (Finset.mem_univ i)
  rw [sum_length] at he
  change (block α c i).length + (∑ k ∈ Finset.univ.erase i, (block α c k).length) =
    α.length at he
  have hle : (block α c j).length ≤ ∑ k ∈ Finset.univ.erase i, (block α c k).length :=
    Finset.single_le_sum (f := fun k => (block α c k).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have hpos := block_pos α c j
  omega

/-! ## Mixed derivatives in the application order of Commutator -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def directional (e : ι → E) (i : ι) (q : E → F) (x : E) := fderiv ℝ q x (e i)

def mixed (e : ι → E) (α : List ι) (q : E → F) :=
  Commutator.mixed (directional e) α q

theorem scalar_mixed (e : ι → E) (α : List ι) (q : E → ℝ) :
    mixed e α q = Commutator.mixed (Commutator.directional e) α q := rfl

theorem mixed_cons (e : ι → E) (i : ι) (α : List ι) (q : E → F) :
    mixed e (i :: α) q = mixed e α (directional e i q) := rfl

theorem mixed_unpack (e : ι → E) (v : Fin n → ι) {q : E → F} (hq : ContDiff ℝ ∞ q)
    (x : E) : mixed e (unpack v) q x = iteratedFDeriv ℝ n q x (e ∘ v) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have hd := (contDiff_infty_iff_fderiv.mp hq).2
    have hs : ContDiff ℝ ∞ (directional e (v (Fin.last n)) q) :=
      hd.clm_apply contDiff_const
    rw [unpack, mixed_cons, ih _ hs, iteratedFDeriv_succ_apply_right]
    exact iteratedFDeriv_clm_apply_const_apply (contDiff_infty.mp hd n) (i := n) le_rfl
      (x := x) (u := e (v (Fin.last n))) (m := e ∘ Fin.init v)

theorem mixed_slots (e : ι → E) (α : List ι) {q : E → F} (hq : ContDiff ℝ ∞ q)
    (x : E) : mixed e α q x = iteratedFDeriv ℝ α.length q x (e ∘ slots α) := by
  have h := mixed_unpack e (slots α) hq x
  rw [unpack_slots] at h
  exact h

/-- Faà di Bruno's formula with the mixed partial on every factor.
The empty list gives the ordinary composition. -/
theorem partition_sum (e : ι → E) (α : List ι) {q : E → F} {f : F → G}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (x : E) :
    mixed e α (f ∘ q) x = ∑ c : OrderedFinpartition α.length,
      iteratedFDeriv ℝ c.length f (q x) (fun i => mixed e (block α c i) q x) := by
  rw [mixed_slots e α (hf.comp hq),
    iteratedFDeriv_comp (contDiff_infty.mp hf α.length).contDiffAt
      (contDiff_infty.mp hq α.length).contDiffAt (i := α.length) le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  rw [ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, block,
    fun v => mixed_unpack e v hq x]
  rfl

def remainder (e : ι → E) (α : List ι) (ha : 0 < α.length) (f : F → G) (q : E → F)
    (x : E) := ∑ c ∈ rest ha,
  iteratedFDeriv ℝ c.length f (q x) (fun i => mixed e (block α c i) q x)

/-- The first differential appears exactly once, with coefficient one. -/
theorem leading (e : ι → E) (α : List ι) (ha : 0 < α.length) {q : E → F} {f : F → G}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (x : E) :
    mixed e α (f ∘ q) x =
      fderiv ℝ f (q x) (mixed e α q x) + remainder e α ha f q x := by
  rw [partition_sum e α hq hf x, ← Finset.add_sum_erase _ _ (Finset.mem_univ (single ha))]
  have hblock : block α (single ha) (0 : Fin 1) = α := unpack_slots α
  change iteratedFDeriv ℝ 1 f (q x) (fun i => mixed e (block α (single ha) i) q x) +
    remainder e α ha f q x = _
  rw [iteratedFDeriv_one_apply, hblock]

/-! ## Subtracting the reference graph -/

theorem mixed_sub (e : ι → E) (α : List ι) {q r : E → F}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    mixed e α (q - r) = mixed e α q - mixed e α r := by
  induction α generalizing q r with
  | nil => rfl
  | cons i α ih =>
    have he : directional e i (q - r) = directional e i q - directional e i r := by
      funext x
      unfold directional
      rw [fderiv_sub' ((contDiff_infty_iff_fderiv.mp hq).1 x)
        ((contDiff_infty_iff_fderiv.mp hr).1 x)]
      rfl
    rw [mixed_cons, he, mixed_cons, mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hq).2.clm_apply contDiff_const)
      ((contDiff_infty_iff_fderiv.mp hr).2.clm_apply contDiff_const)

/-- Subtract two multilinear expressions by replacing one argument at a time.
The coefficient difference multiplies only reference factors. -/
theorem multilinear_difference
    (L K : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) (v w : Fin n → F) :
    L v - K w = (L - K) w +
      ∑ i, L (fun j => if j < i then v j else if j = i then v j - w j else w j) := by
  have h := L.toMultilinearMap.map_piecewise_sub_map_piecewise v w w Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, if_true,
    ContinuousMultilinearMap.coe_coe] at h
  rw [ContinuousMultilinearMap.sub_apply]
  calc
    _ = (L w - K w) + (L v - L w) := by abel
    _ = _ := by
      refine congrArg ((L w - K w) + ·) (h.trans ?_)
      refine Finset.sum_congr rfl fun i _ => congrArg L (funext fun j => ?_)
      by_cases hlt : j < i
      · simp [hlt]
      · by_cases he : j = i
        · subst j
          simp
        · simp [hlt, he]

/-- The i-th slot carries the derivative of the perturbation. Earlier
slots are evaluated on q and later slots on the reference r. -/
def replaced (e : ι → E) (α : List ι) (c : OrderedFinpartition α.length) (q r : E → F)
    (x : E) (i j : Fin c.length) :=
  if j < i then mixed e (block α c j) q x
  else if j = i then mixed e (block α c j) (q - r) x
  else mixed e (block α c j) r x

theorem replaced_self (e : ι → E) (α : List ι) (c : OrderedFinpartition α.length)
    (q r : E → F) (x : E) (i : Fin c.length) :
    replaced e α c q r x i i = mixed e (block α c i) (q - r) x := by
  simp [replaced]

/-- Every summand contains either a coefficient difference evaluated
on reference factors or a derivative of the perturbation in one slot. -/
theorem remainder_difference (e : ι → E) (α : List ι) (ha : 0 < α.length)
    (f : F → G) {q r : E → F} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (x : E) :
    remainder e α ha f q x - remainder e α ha f r x =
    ∑ c ∈ rest ha,
      ((iteratedFDeriv ℝ c.length f (q x) - iteratedFDeriv ℝ c.length f (r x))
        (fun i => mixed e (block α c i) r x) +
      ∑ i, iteratedFDeriv ℝ c.length f (q x) (replaced e α c q r x i)) := by
  unfold remainder
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [multilinear_difference]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (iteratedFDeriv ℝ c.length f (q x)) (funext fun j => ?_)
  rw [replaced, mixed_sub e (block α c j) hq hr, Pi.sub_apply]

/-- The reference derivative of order n is paired with a coefficient
difference. The derivative of the perturbation of order n occurs once. -/
theorem leading_difference (e : ι → E) (α : List ι) (ha : 0 < α.length)
    {q r : E → F} {f : F → G} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hf : ContDiff ℝ ∞ f) (x : E) :
    mixed e α ((f ∘ q) - (f ∘ r)) x =
      fderiv ℝ f (q x) (mixed e α (q - r) x) +
      (fderiv ℝ f (q x) - fderiv ℝ f (r x)) (mixed e α r x) +
      (remainder e α ha f q x - remainder e α ha f r x) := by
  rw [mixed_sub e α (hf.comp hq) (hf.comp hr), Pi.sub_apply, leading e α ha hq hf,
    leading e α ha hr hf, mixed_sub e α hq hr, Pi.sub_apply,
    ContinuousLinearMap.sub_apply, map_sub]
  abel

end
end Cusp.Chain
