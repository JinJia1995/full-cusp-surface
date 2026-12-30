import MHDFourCusp.RecoveryProductCoefficients

/-!
# The columns remaining after normal recovery

Decompose a retained singleton into geometry and state. Its geometry
is a shifted derivative with no spacing loss. Its state has zero label
slot. If time hit the coefficient, its time slot also vanishes, so every
surviving state derivative has lost one time letter.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)

def statePart (q : Chart) (α : Word) (i : Index) (x : Point) (j : Index) :=
  Frame.πH (Fin 2) State (retained q α i x j)

def basePart (q : Chart) (α : Word) (i : Index) (x : Point) :=
  retained q α i x - statePart q α i x

variable {q : Chart} {N : ℕ} {m U : ℝ} {x : Point} {α : Word} {i j : Index}

theorem base_or_zero (h : Smooth q x) (α : Word) (i j : Index) :
    basePart q α i x j = 0 ∨ basePart q α i x j = geometric q (j :: α.erase i) x := by
  simp only [basePart,Pi.sub_apply,statePart,Frame.complement]
  by_cases hj : j = normalIndex
  · subst j
    right
    simp only [retained,if_true,geometric]
  rw [retained,if_neg hj,input]
  split
  · left
    rfl
  · right
    rw [jet_gradient h.packed,← jet_cons]
    rfl

theorem slot_zero (q : Chart) (α : Word) (i : Index) (x : Point) :
    statePart q α i x normalIndex = 0 := by
  rw [statePart, Frame.πH_apply, retained_zero]
  rfl

theorem state_or_zero (h : Smooth q x) (α : Word) (i j : Index) :
    statePart q α i x j = 0 ∨ ((i = none → j ≠ none) ∧
      ‖statePart q α i x j‖ ≤ ‖jet (j :: α.erase i) (state q) x‖) := by
  by_cases hj : j = normalIndex
  · subst j
    exact Or.inl (slot_zero ..)
  rw [statePart,retained,if_neg hj,input]
  split
  · left
    exact map_zero _
  · rename_i hn
    right
    refine ⟨fun hi hj => hn ⟨hj,hi⟩,?_⟩
    rw [jet_gradient h.packed,← jet_cons,Frame.πH_apply]
    let v := jet (j :: α.erase i) (state q) x
    change ‖((0 : State),(0 : Normal.Geometry (Fin 2)),v.2.2)‖ ≤ ‖v‖
    rw [Prod.norm_def,Prod.norm_def ((0 : Normal.Geometry (Fin 2)),v.2.2),norm_zero,norm_zero,
      max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _)]
    exact (norm_snd_le v.2).trans (norm_snd_le v)

theorem shift_le (hi : i ∈ α) (j : Index) :
    power (j :: α.erase i) ≤ power α + 3/10 := by
  obtain ⟨hn,hp⟩ := removed hi rfl
  refine long_le hn.le ?_
  rw [List.count_cons]
  split <;> omega

theorem time_le (hi : none ∈ α) (hj : j ≠ none) (h : 1 ≤ power α) :
    power (j :: α.erase none) ≤ power α - 3/10 := by
  have hp := List.count_pos_iff.mpr hi
  have hn : (j :: α.erase none).length = α.length := (removed hi rfl).1
  have he : (j :: α.erase none).count none + 1 = α.count none := by
    rw [List.count_cons_of_ne hj,List.count_erase_self]
    omega
  have hd : degree (j :: α.erase none) + 3/10 = degree α := by
    simp only [degree,Weights.degree,hn,← he,Nat.cast_add,Nat.cast_one]
    ring
  rw [power_eq]
  exact max_le (by linarith only [h]) (by linarith only [hd,degree_weight α])

theorem weighted_pi {w A : ℝ} (f : Grad Q) (hw : 0 ≤ w)
    (hf : ∀ j, w * ‖f j‖ ≤ A) : w * ‖f‖ ≤ A := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖f j‖) Finset.univ_nonempty
  have hh : ‖f‖ ≤ ‖f j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (Finset.mem_univ _)
  exact (mul_le_mul_of_nonneg_left hh hw).trans (hf j)

namespace Data
variable (h : Data q N m U x)
include h

theorem base_bound (ha : α.length = N) (hi : i ∈ α) :
    m ^ (power α + 3/10) * ‖basePart q α i x‖ ≤ size q N m x := by
  apply weighted_pi _ (Real.rpow_pos_of_pos h.pos _).le
  intro j
  rcases base_or_zero h.smooth α i j with hz | he
  · rw [hz,norm_zero,mul_zero]
    exact Real.sqrt_nonneg _
  rw [he]
  exact weaken h.pos h.small (shift_le hi j) (norm_nonneg _)
    (h.geometry (by simp) (removed hi ha).1.le)

theorem space_bound (ha : α.length = N) (hi : i ∈ α) :
    m ^ (power α + 3/10) * (Real.sqrt (q.J x) * ‖statePart q α i x‖) ≤ size q N m x := by
  rw [← mul_assoc]
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  apply weighted_pi _ (mul_nonneg hw (Real.sqrt_nonneg _))
  intro j
  rcases state_or_zero h.smooth α i j with hz | ⟨_,he⟩
  · rw [hz,norm_zero,mul_zero]
    exact Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hw (Real.sqrt_nonneg _))).trans ?_
  rw [mul_assoc]
  exact weaken h.pos h.small (shift_le hi j) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (h.state_jet (by simp) (removed hi ha).1.le)

theorem time_bound (ha : α.length = N) (hi : none ∈ α) (hp : 1 ≤ power α) :
    m ^ (power α + 3/10) * ‖statePart q α none x‖ ≤ size q N m x := by
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  apply weighted_pi _ hw
  intro j
  rcases state_or_zero h.smooth α none j with hz | ⟨hj,he⟩
  · rw [hz,norm_zero,mul_zero]
    exact Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left he hw).trans ?_
  have hl : power (j :: α.erase none) + 1/2 ≤ power α + 3/10 := by
    linarith only [time_le hi (hj rfl) hp]
  apply weaken h.pos h.small hl (norm_nonneg _)
  rw [Real.rpow_add h.pos,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.spacing_sqrt (norm_nonneg _))
    (Real.rpow_pos_of_pos h.pos _).le).trans (h.state_jet (by simp) (removed hi ha).1.le)

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
