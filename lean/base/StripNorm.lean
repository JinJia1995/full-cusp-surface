import Frame
import Equivalence
import Words

/-!
# The full strip norm

A word of order n contributes four groups of squares. First differentiate
the graph, then insert the spacing. Only at n = N does k carry the
additional inverse spacing. Transverse arrays use sums of squares, while
the normed spaces in the composition estimates use the maximum norm.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unweighted values and geometry. -/
def base (w : Q ι E) (p : ℝ) : ℝ :=
  ‖w.1‖^2 + p^2 + w.2.1.1^2 + Equivalence.sq w.2.1.2

def state (w : Q ι E) : ℝ := ‖w.2.2.1‖^2 + sq w.2.2.2

def density (N n : ℕ) (J : ℝ) (w : Q ι E) (p : ℝ) : ℝ :=
  base w p + J * state w + if n = N then Equivalence.sq w.2.1.2 / J else 0

theorem array_sq {B : Type*} [NormedAddCommGroup B] (v : ι → B) : ‖v‖^2 ≤ sq v := by
  apply (Real.le_sqrt (norm_nonneg _) (sq_nonnegative _)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply (Real.le_sqrt (norm_nonneg _) (sq_nonnegative _)).mpr
  exact Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem pair_sq {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (v : A × B) : ‖v‖^2 ≤ ‖v.1‖^2 + ‖v.2‖^2 := by
  rw [Prod.norm_def]
  rcases max_choice ‖v.1‖ ‖v.2‖ with h | h
  · rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)

section Density
omit [NormedSpace ℝ E]
variable (w : Q ι E) (p : ℝ) {N n : ℕ} {J : ℝ}

theorem base_nonneg : 0 ≤ base w p :=
  add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (sq_nonnegative _)

theorem state_nonneg : 0 ≤ state w := add_nonneg (sq_nonneg _) (sq_nonnegative _)

theorem base_le (hJ : 0 ≤ J) : base w p ≤ density N n J w p := by
  unfold density
  refine (le_add_of_nonneg_right (mul_nonneg hJ (state_nonneg w))).trans
    (le_add_of_nonneg_right ?_)
  split
  · exact div_nonneg (sq_nonnegative _) hJ
  · exact le_rfl

theorem state_le (hJ : 0 ≤ J) : J * state w ≤ density N n J w p := by
  unfold density
  refine (le_add_of_nonneg_left (base_nonneg w p)).trans (le_add_of_nonneg_right ?_)
  split
  · exact div_nonneg (sq_nonnegative _) hJ
  · exact le_rfl

theorem inverse_le (hJ : 0 ≤ J) : Equivalence.sq w.2.1.2 / J ≤ density N N J w p := by
  rw [density, if_pos rfl]
  exact le_add_of_nonneg_left (add_nonneg (base_nonneg w p) (mul_nonneg hJ (state_nonneg w)))

theorem state_sq : ‖w.2.2‖^2 ≤ state w :=
  (pair_sq w.2.2).trans (add_le_add le_rfl (array_sq w.2.2.2))

theorem basic_sq : ‖(w.1,w.2.1)‖^2 ≤ base w p := by
  refine (pair_sq _).trans (add_le_add le_rfl (pair_sq _)) |>.trans ?_
  simp only [Real.norm_eq_abs, sq_abs, base]
  linarith only [array_sq w.2.1.2, sq_nonneg p]

theorem full_sq (hJ : 0 ≤ J) (hi : J ≤ 1) : J * ‖w‖^2 ≤ density N n J w p := by
  have hq : ‖w‖^2 ≤ base w p + state w := by
    have he : ‖w‖ = ‖((w.1,w.2.1),w.2.2)‖ := by simp only [Prod.norm_def, max_assoc]
    rw [he]
    exact (pair_sq _).trans (add_le_add (basic_sq w p) (state_sq w))
  refine (mul_le_mul_of_nonneg_left hq hJ).trans ?_
  rw [mul_add, density]
  refine (add_le_add (mul_le_of_le_one_left (base_nonneg w p) hi) le_rfl).trans
    (le_add_of_nonneg_right ?_)
  split
  · exact div_nonneg (sq_nonnegative _) hJ
  · exact le_rfl
end Density

theorem geometry_sq (w : Q ι E) (p : ℝ) : ‖w - πH ι E w‖^2 ≤ base w p := by
  rw [complement]
  have he : ‖(w.2.1,(0 : Normal.State ι E))‖ = ‖w.2.1‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [Prod.norm_def]
  change (max ‖w.1‖ ‖(w.2.1, (0 : Normal.State ι E))‖)^2 ≤ _
  rw [he, ← Prod.norm_def (w.1,w.2.1)]
  exact basic_sq w p

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {α : List κ}

def words (κ : Type*) [Fintype κ] [DecidableEq κ] (N : ℕ) : Finset (List κ) :=
  Finset.univ.image (fun a : Composition.Words κ N => unpack a.2)

theorem mem_words : α ∈ words κ N ↔ α.length ≤ N := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    rw [length_unpack]
    exact Nat.le_of_lt_succ a.1.isLt
  · intro hn
    let a : Composition.Words κ N := ⟨⟨α.length, Nat.lt_succ_of_le hn⟩,slots α⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, unpack_slots α⟩

def term (P : Family T Ω) (N : ℕ) (e : κ → D) (X : T → Ω → D)
    (u : T → D → Q ι E) (f : T → D → ℝ) (α : List κ) (s : T) (z : Ω) : ℝ :=
  density N α.length (P.J s z) (mixed e α (u s) (X s z)) (mixed e α (f s) (X s z))

def total (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) (f : T → D → ℝ) (s : T) : ℝ :=
  ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 *
    ∫ z, term P N e X u f α s z ∂m

/-- Here u and f are the graph and position differences. -/
structure Energy (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) (f : T → D → ℝ) : Prop where
  chart : ∀ s, Continuous (X s)
  field : ∀ s, ContDiff ℝ ∞ (u s)
  position : ∀ s, ContDiff ℝ ∞ (f s)
  identity : ∀ s, total m P d N e t X u f s = P.F s ^ 2

end
end Cusp.StripNorm
