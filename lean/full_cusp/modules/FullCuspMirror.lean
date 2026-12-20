import FullCuspNative

/-!
# Reflection of a mixed jet through the last slice

With time nodes at negative integer multiples of the distance to the
top, a time derivative contributes the corresponding negative integer.
Spatial derivatives do not change the coefficient. Reproduction of
monomials of degrees 0 through 12 makes the two one-sided jets coincide.
This is an extension as a function, with no equation imposed above the top.
-/
namespace Cusp.FullMixed.Mirror
open Set Filter Cartesian Chain
open scoped Topology ContDiff
noncomputable section

def slope (i : Fin 13) : ℝ := -((i.val : ℝ)+1)

structure Weights where
  val : Fin 13 → ℝ
  exactness : ∀ k : ℕ, k ≤ 12 → ∑ i, val i * slope i ^ k = 1

def timeNode (T : ℝ) (i : Fin 13) (x : Coord) : Coord :=
  (T + slope i * (x.1-T),x.2)

def velocity (i : Fin 13) : Coord →L[ℝ] Coord :=
  (slope i • ContinuousLinearMap.fst ℝ ℝ _).prod (ContinuousLinearMap.snd ℝ ℝ _)

theorem node_deriv (T : ℝ) (i : Fin 13) (x : Coord) :
    HasFDerivAt (timeNode T i) (velocity i) x :=
  ((((hasFDerivAt_fst.sub_const T).const_mul (slope i)).const_add T).prodMk hasFDerivAt_snd)

theorem velocity_dir (i : Fin 13) (j : Cartesian.Index 2) :
    velocity i (dir j) = slope i ^ ([j].count none) • dir j := by
  cases j with
  | none => simp [velocity,dir,List.count_singleton]
  | some j => cases j using Fin.cases <;> simp [velocity,dir,List.count_singleton]

def cap (s T : ℝ) := T + (T-s)/13

def block (s T R : ℝ) : Set Coord :=
  Icc s T ×ˢ (univ ×ˢ Icc (-R) R)

theorem block_closed (s T R : ℝ) : IsClosed (block s T R) :=
  isClosed_Icc.prod (isClosed_univ.prod isClosed_Icc)

variable {s T R : ℝ} {x : Coord}

theorem cover : box s (cap s T) R ⊆ block s T R ∪ block T (cap s T) R := by
  intro x hx
  rcases le_total x.1 T with h|h
  · exact Or.inl ⟨⟨hx.1.1.le,h⟩,hx.2.1,Ioo_subset_Icc_self hx.2.2⟩
  · exact Or.inr ⟨⟨h,hx.1.2.le⟩,hx.2.1,Ioo_subset_Icc_self hx.2.2⟩

theorem node_maps (i : Fin 13) :
    MapsTo (timeNode T i) (block T (cap s T) R) (block s T R) := by
  intro x hx
  have hi : (i.val : ℝ) ≤ 12 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h := sub_nonneg.mpr hx.1.1
  have h' := hx.1.2
  unfold cap at h'
  refine ⟨⟨?_,?_⟩,hx.2⟩
  · dsimp [timeNode,slope]
    linarith [mul_le_mul_of_nonneg_right hi h]
  · dsimp [timeNode,slope]
    linarith [mul_nonneg (show 0 ≤ (i.val : ℝ) + 1 by positivity) h]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Weights) (P : List (Cartesian.Index 2) → Coord → F)
    {α : List (Cartesian.Index 2)}

def above (T : ℝ) (α : List (Cartesian.Index 2)) (x : Coord) : F :=
  ∑ i, (w.val i * slope i ^ (α.count none)) • P α (timeNode T i x)

def extend (T : ℝ) (α : List (Cartesian.Index 2)) (x : Coord) : F :=
  if x.1 ≤ T then P α x else above w P T α x

theorem below (hx : x.1 ≤ T) : extend w P T α x = P α x := if_pos hx

theorem above_eq (hw : α.length ≤ 12) (hx : T ≤ x.1) :
    extend w P T α x = above w P T α x := by
  rcases hx.eq_or_lt with h|h
  · rw [below w P h.ge]
    have hn (i : Fin 13) : timeNode T i x = x := by
      simp [timeNode,h]
    simp only [above,hn,← Finset.sum_smul,w.exactness _ (List.count_le_length.trans hw),one_smul]
  · exact if_neg (not_le.mpr h)

theorem extend_continuous (hw : α.length ≤ 12) (h : ContinuousOn (P α) (block s T R)) :
    ContinuousOn (extend w P T α) (box s (cap s T) R) := by
  apply ContinuousOn.mono _ cover
  apply ContinuousOn.union_isClosed (block_closed _ _ _) (block_closed _ _ _)
  · exact h.congr (fun _ hx => below w P hx.1.2)
  · have hn (i : Fin 13) : Continuous (timeNode T i) :=
      continuous_iff_continuousAt.mpr fun x => (node_deriv T i x).continuousAt
    have hc : ContinuousOn (above w P T α) (block T (cap s T) R) :=
      continuousOn_finset_sum _ fun i _ =>
        (h.comp (hn i).continuousOn (node_maps i)).const_smul _
    exact hc.congr (fun _ hx => above_eq w P hw hx.1.1)

theorem above_deriv (hx : x ∈ block T (cap s T) R)
    (hd : ∀ y ∈ block s T R, HasFDerivWithinAt (P α)
      (assemble (fun j => P (α ++ [j]) y)) (block s T R) y) :
    HasFDerivWithinAt (above w P T α)
      (assemble (fun j => above w P T (α ++ [j]) x)) (block T (cap s T) R) x := by
  have hn (i : Fin 13) := ((hd _ (node_maps i hx)).comp x
    (node_deriv T i x).hasFDerivWithinAt (node_maps i)).const_smul
      (w.val i * slope i ^ (α.count none))
  apply (HasFDerivWithinAt.sum (u := Finset.univ) (fun i _ => hn i)).congr_fderiv
  apply dir_ext
  intro j
  rw [assemble_dir,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,velocity_dir,
    map_smul,assemble_dir,smul_smul,List.count_append,pow_add,mul_assoc]

theorem extend_deriv (hw : α.length < 12) (hx : x ∈ box s (cap s T) R)
    (hd : ∀ y ∈ block s T R, HasFDerivWithinAt (P α)
      (assemble (fun j => P (α ++ [j]) y)) (block s T R) y) :
    HasFDerivAt (extend w P T α)
      (assemble (fun j => extend w P T (α ++ [j]) x)) x := by
  apply HasFDerivWithinAt.hasFDerivAt _
    (mem_of_superset ((box_open _ _ _).mem_nhds hx) cover)
  apply HasFDerivWithinAt.union
  · by_cases h : x ∈ block s T R
    · simp only [below w P h.1.2]
      exact (hd x h).congr (fun _ hy => below w P hy.1.2) (below w P h.1.2)
    · exact .of_not_mem_closure (by rwa [(block_closed _ _ _).closure_eq])
  · by_cases h : x ∈ block T (cap s T) R
    · have he (j : Cartesian.Index 2) :
          extend w P T (α ++ [j]) x = above w P T (α ++ [j]) x :=
        above_eq w P (by simp only [List.length_append,List.length_singleton]; omega) h.1.1
      simp only [he]
      exact (above_deriv w P h hd).congr (fun _ hy => above_eq w P hw.le hy.1.1)
        (above_eq w P hw.le h.1.1)
    · exact .of_not_mem_closure (by rwa [(block_closed _ _ _).closure_eq])

theorem extend_periodic {p : Fin 2 → ℝ} (h : ∀ t a, Function.Periodic
    (fun y => P α (t,y,a)) p) (T t a : ℝ) :
    Function.Periodic (fun y => extend w P T α (t,y,a)) p := by
  intro y
  simp only [extend,above,timeNode]
  have he (u : ℝ) : P α (u,y+p,a) = P α (u,y,a) := h u a y
  simp only [he]

end
end Cusp.FullMixed.Mirror
#print axioms Cusp.FullMixed.Mirror.extend_deriv

