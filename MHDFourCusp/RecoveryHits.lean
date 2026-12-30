import MHDFourCusp.Recovery

/-!
# Label derivatives in the singleton commutators

In a term with one derivative on the principal matrix, the remaining
column has order |α|. Isolate its label derivative of (V,W), retaining
the geometric entries and every other direction in the original row.
The p-fold derivative of the time matrix has already been separated.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Filter Topology
open PressureRows (Chart)
open scoped ContDiff

/-- Input to a singleton hit on the matrix. The time-time entry is
accounted for by the exceptional term in the pressure row. -/
def input (q : Chart) (α : Word) (i : Index) (x : Point) (j : Index) : Q :=
  if j = none ∧ i = none then 0 else jet (α.erase i) (gradient (state q)) x j

def retained (q : Chart) (α : Word) (i : Index) (x : Point) (j : Index) : Q :=
  if j = normalIndex then geometric q (normalIndex :: α.erase i) x else input q α i x j

def retainedHits (q : Chart) (α : Word) (x : Point) : Rows :=
  ∑ i, α.count i • step i (operator q.e ∘ state q) x (retained q α i x)

def insertion (v : H) : Grad Q := Pi.single normalIndex (Frame.embed (Fin 2) State v)

def hit (q : Chart) (α : Word) (i : Index) (x : Point) : Rows :=
  step i (operator q.e ∘ state q) x (insertion (normal q (α.erase i) x))

def hits (q : Chart) (α : Word) (x : Point) : Rows := ∑ i, α.count i • hit q α i x

def hitSq (q : Chart) (α : Word) (x : Point) := ‖hits q α x‖^2

/-- The remaining part of the actual source. In the label slot of
each singleton the two state components vanish identically. -/
def reduced (q : Chart) (α : Word) (x : Point) : Rows :=
  minor q α x + (nonlinear α (forcing q.e) (state q) x -
    nonlinear α (operator q.e) (state q) x (gradient (state q) x) -
    retainedHits q α x - interior 2 α (operator q.e ∘ state q) (gradient (state q)) x)

variable {q : Chart} {x : Point} {α : Word}

theorem input_split (h : Smooth q x) (α : Word) (i : Index) :
    input q α i x = retained q α i x + insertion (normal q (α.erase i) x) := by
  funext j
  by_cases hj : j = normalIndex
  · subst j
    have hn : normalIndex ≠ none := by simp [normalIndex]
    simp only [input, retained, insertion, Pi.add_apply, Pi.single_eq_same, hn,
      false_and, if_false, if_true, jet_gradient h.packed, ← jet_cons]
    simp [normal, geometric, Frame.embed_apply, Prod.mk_add_mk]
  · simp [retained, insertion, hj, Pi.single_apply]

theorem retained_zero (q : Chart) (α : Word) (i : Index) (x : Point) :
    (retained q α i x normalIndex).2.2 = 0 := by simp [retained, geometric]

theorem other_split (h : Smooth q x) (α : Word) :
    other α (operator q.e) (state q) x = retainedHits q α x + hits q α x := by
  have he : other α (operator q.e) (state q) x =
      ∑ i, α.count i • step i (operator q.e ∘ state q) x (input q α i x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index)), other]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
    · unfold input
      simp
    · intro i hi
      unfold input single
      simp only [(Finset.mem_erase.mp hi).1, and_false, if_false]
  simp only [he, input_split h, map_add, smul_add, Finset.sum_add_distrib, retainedHits, hits, hit]

theorem remainder_split (h : Smooth q x) (α : Word) :
    remainder q α x = reduced q α x - hits q α x := by
  rw [remainder, rest, other_split h, reduced]
  abel

/-- This is the fine source entering the top-order energy identity.
The decomposition preserves the exceptional time term and its sign. -/
theorem split_corrected (h : Smooth q x) (hn : 2 ≤ α.length) :
    Coupling.Split (source q α x) (field q α x) (α.count none : ℝ) (step none q.J x)
      (Top.frozen q α x)
      (pieces (fine (reduced q α x - hits q α x))) := by
  rw [← remainder_split h]
  exact h.split_corrected hn

theorem insertion_le (v : H) : ‖insertion v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases hj : j = normalIndex
  · subst j
    rw [insertion, Pi.single_eq_same, Frame.embed_apply, Prod.norm_def,
      Prod.norm_def ((0 : Normal.Geometry (Fin 2)), v), norm_zero, norm_zero,
      max_eq_right (norm_nonneg v), max_eq_right (norm_nonneg v)]
  · simp [insertion, Pi.single_apply, hj]

theorem count_sum (α : Word) : (∑ i, (α.count i : ℝ)) = α.length := by
  induction α with
  | nil => simp
  | cons i α ih =>
    simp only [List.count_cons, Nat.cast_add, beq_iff_eq, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_add_distrib, ih, List.length_cons]
    simp

theorem counted_sq (α : Word) (f : Index → Rows) :
    ‖∑ i, α.count i • f i‖^2 ≤ (α.length : ℝ) * ∑ i, (α.count i : ℝ) * ‖f i‖^2 := by
  have hn : ‖∑ i, α.count i • f i‖ ≤ ∑ i, (α.count i : ℝ) * ‖f i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_nsmul_le)
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  rw [← count_sum]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (f := fun i => (α.count i : ℝ)) (g := fun i => (α.count i : ℝ) * ‖f i‖^2)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun _ _ => by ring)

variable {u : State} {r R δ B M L C D : ℝ}

namespace Bounds
variable {K : Set Q} (g : Bounds q.e u r R δ B M L C K)
include g

theorem hit_bound (h : Smooth q x) (hk : state q x ∈ K)
    (hd : ∀ i, ‖gradient (state q) x i‖ ≤ D) (α : Word) (i : Index) :
    ‖hit q α i x‖^2 ≤ (C * D)^2 * normalSq q (α.erase i) x := by
  have he : step i (operator q.e ∘ state q) x =
      fderiv ℝ (operator q.e) (state q x) (gradient (state q) x i) := by
    unfold step Chain.directional
    rw [fderiv_comp x ((op_smooth h.regular).differentiableAt (by simp))
      (h.packed.differentiableAt (by simp))]
    rfl
  have hb : ‖step i (operator q.e ∘ state q) x‖ ≤ C * D := by
    rw [he]
    exact ((fderiv ℝ (operator q.e) (state q x)).le_opNorm _).trans
      (mul_le_mul (g.op_bound _ hk) (hd i) (norm_nonneg _) g.derivative.le)
  unfold hit normalSq
  exact (Equivalence.op_sq (pow_le_pow_left₀ (norm_nonneg _) hb 2) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (insertion_le _) 2)
      (sq_nonneg _))

theorem hits_bound (h : Smooth q x) (hk : state q x ∈ K)
    (hd : ∀ i, ‖gradient (state q) x i‖ ≤ D) (α : Word) :
    hitSq q α x ≤ (α.length : ℝ) * (C * D)^2 *
      ∑ i, (α.count i : ℝ) * normalSq q (α.erase i) x := by
  rw [mul_assoc, Finset.mul_sum]
  refine (counted_sq α (fun i => hit q α i x)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  rw [mul_left_comm ((C * D)^2)]
  exact mul_le_mul_of_nonneg_left (g.hit_bound h hk hd α i) (Nat.cast_nonneg _)

end Bounds

end MHDFourCusp.MHD.PressureWord.Recovery
end
