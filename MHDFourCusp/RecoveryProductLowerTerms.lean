import MHDFourCusp.RecoveryProductLowerTime

/-!
# Products in the commutator at orders below N

For two or more hits the differentiated state column has strictly
lower order. The full power of its weight is then available even
with an extra time direction. For exactly one hit we use the
separation of the time column.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart Eigen)
open Commutator (splits)
open scoped ContDiff

variable {q : Chart} {e : Eigen} {K : Set Q} {N : ℕ} {m U P T : ℝ} {x : Point}
  {α β γ : Word} {i : Index}

structure LowerUniform (e : Eigen) (K : Set Q) (N : ℕ) (U P : ℝ) : Prop where
  pos : 0 ≤ P
  op : Composition (N-1) (N-1) K U P (operator e)
  rhs : Composition (N-1) (N-1) K U P (forcing e)

theorem Composition.mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q → F} {C : ℝ} (hc : C ≤ P) (h : Composition N N K U C f) :
    Composition N N K U P f := by
  intro m T Y x hm hm' ht hY hk hy α ha _
  exact Tame.mono (fun β hb => h hm hm' ht hY hk hy β hb hb) ht hc α ha

theorem lower_uniform (N : ℕ) (hK : IsCompact K) (hU : 1 ≤ U)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ P : ℝ, 0 ≤ P ∧ LowerUniform e K N U P := by
  have hU' := zero_le_one.trans hU
  obtain ⟨a,ha,A⟩ := composition (N-1) (N-1) hK hU' (fun z hz => op_smooth (hr z hz))
  obtain ⟨b,_,B⟩ := composition (N-1) (N-1) hK hU' (fun z hz => forcing_smooth (hr z hz))
  have hp := ha.trans (le_max_left _ b)
  exact ⟨max a b,hp,hp,A.mono (le_max_left _ _),B.mono (le_max_right _ _)⟩

def pairCost (U P : ℝ) := P * U + U

def lowerCost (N : ℕ) (U P : ℝ) := P + (2:ℝ)^N * pairCost U P

theorem pairCost_nonneg (hu : 0 ≤ U) (hp : 0 ≤ P) : 0 ≤ pairCost U P :=
  add_nonneg (mul_nonneg hp hu) hu

theorem lowerCost_nonneg (N : ℕ) (hu : 0 ≤ U) (hp : 0 ≤ P) : 0 ≤ lowerCost N U P :=
  add_nonneg hp (mul_nonneg (by positivity) (pairCost_nonneg hu hp))

namespace Data
variable (h : Data q N m U x)
include h

theorem lower_tame (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T) :
    Tame (N-1) m T U (state q) x := by
  intro β hb
  refine ⟨fun hh => h.sup β (by omega),fun hp => ?_⟩
  have hw := hy β (lower_mem hp (by omega))
  exact hw.trans (le_mul_of_one_le_left
    ((mul_nonneg (Real.rpow_pos_of_pos h.pos _).le (norm_nonneg _)).trans hw) h.one)

variable (hα : α ∈ Hierarchy.lower N) (ht : 0 ≤ T)
  (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
  (hp : 0 ≤ P) (hc : Tame (N-1) m T P (operator q.e ∘ state q) x)
include hα ht hy hp hc

theorem one_hit (he : ([i],γ) ∈ splits 1 α) :
    m ^ power α * ‖jet [i] (operator q.e ∘ state q) x
      (jet γ (gradient (state q)) x)‖ ≤ pairCost U P * (T + lossTerm q N m x) := by
  have hn : 1 ≤ N-1 := by have := lower_pos hα;have := Hierarchy.below hα;omega
  have hw := (Real.rpow_pos_of_pos h.pos (power α)).le
  let v := jet γ (gradient (state q)) x
  change m ^ power α * ‖step i (operator q.e ∘ state q) x v‖ ≤ _
  rw [separated i v,map_add,pairCost,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ((h.extra_bound hα he).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) h.nonneg))
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul ((hc.first hn i).trans (le_mul_of_one_le_right hp h.one))
    ((h.ordinary_bound hα he ht hy).trans (le_add_of_nonneg_right h.loss_nonneg))
    (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hp h.nonneg)

theorem many_hits (he : (β,γ) ∈ splits 1 α) (hb : 2 ≤ β.length) :
    m ^ power α * ‖jet β (operator q.e ∘ state q) x
      (jet γ (gradient (state q)) x)‖ ≤ pairCost U P * (T + lossTerm q N m x) := by
  have hl := Hierarchy.below hα
  have ho := (Commutator.order_of_split he).2
  have hj := split_time he
  obtain ⟨i,hi⟩ := grad_max h.smooth.packed γ
  have hw := (Real.rpow_pos_of_pos h.pos (power α)).le
  have hh := (jet β (operator q.e ∘ state q) x).le_opNorm (jet γ (gradient (state q)) x)
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) hw).trans ?_
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right h.nonneg)
    (le_add_of_nonneg_right h.loss_nonneg) ht (pairCost_nonneg h.nonneg hp))
  apply split_bound h.pos h.small (norm_nonneg _) (norm_nonneg _) (hc β (by omega))
    (h.lower_tame hy (i :: γ) (by rw [List.length_cons];omega))
  · omega
  · rw [List.length_cons];omega
  · exact same_price (by omega) (by omega)
  · apply shorter_price
    · rw [List.length_cons];omega
    · rw [List.count_cons];split <;> omega
  · rw [cons_degree,← add_assoc,split_degree he]
    split <;> linarith only [degree_weight α]

theorem lower_terms :
    m ^ power α * ‖terms 1 α (operator q.e ∘ state q) (gradient (state q)) x‖ ≤
      (2:ℝ)^N * pairCost U P * (T + lossTerm q N m x) := by
  rw [terms,mul_assoc ((2:ℝ)^N)]
  refine sum_splits (Hierarchy.below hα).le _ h.pos
    (mul_nonneg (pairCost_nonneg h.nonneg hp) (add_nonneg ht h.loss_nonneg)) ?_
  intro β γ he
  have hb := (Commutator.order_of_split he).1
  by_cases hh : 2 ≤ β.length
  · exact h.many_hits hα ht hy hp hc he hh
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (show β.length = 1 by omega)
  exact h.one_hit hα ht hy hp hc he

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
