import MHDFourCusp.RecoveryProductLower
import MHDFourCusp.PressureCoreProjection
import MHDFourCusp.PressureErrorProject

/-! The ordinary lower-word estimate depends on the time column only
through the single spatial hit. Keep that column exact under projection. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open Commutator (splits)
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : Chart} {N : ℕ} {m U P T : ℝ} {x : Point}
  {α β γ : Word} {i : Index} {A : Q → Grad Q →L[ℝ] F} {f : Q → F}

namespace Data
variable (h : Data q N m U x) (hα : α ∈ Hierarchy.lower N) (ht : 0 ≤ T)
  (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
  (hp : 0 ≤ P) (hc : Tame (N-1) m T P (A ∘ state q) x)
  (hextra : ∀ {i γ}, ([i],γ) ∈ splits 1 α →
    m ^ power α * ‖step i (A ∘ state q) x
      (extra i (jet γ (gradient (state q)) x))‖ ≤ U * lossTerm q N m x)
include h hα ht hy hp hc

include hextra in
theorem one_hit_core (he : ([i],γ) ∈ splits 1 α) :
    m ^ power α * ‖jet [i] (A ∘ state q) x
      (jet γ (gradient (state q)) x)‖ ≤ pairCost U P * (T + lossTerm q N m x) := by
  have hn : 1 ≤ N-1 := by have := lower_pos hα;have := Hierarchy.below hα;omega
  have hw := (Real.rpow_pos_of_pos h.pos (power α)).le
  let v := jet γ (gradient (state q)) x
  change m ^ power α * ‖step i (A ∘ state q) x v‖ ≤ _
  rw [separated i v,map_add,pairCost,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ((hextra he).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) h.nonneg))
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul ((hc.first hn i).trans (le_mul_of_one_le_right hp h.one))
    ((h.ordinary_bound hα he ht hy).trans (le_add_of_nonneg_right h.loss_nonneg))
    (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hp h.nonneg)

theorem many_hits_core (he : (β,γ) ∈ splits 1 α) (hb : 2 ≤ β.length) :
    m ^ power α * ‖jet β (A ∘ state q) x
      (jet γ (gradient (state q)) x)‖ ≤ pairCost U P * (T + lossTerm q N m x) := by
  have hl := Hierarchy.below hα
  have ho := (Commutator.order_of_split he).2
  have hj := split_time he
  obtain ⟨i,hi⟩ := grad_max h.smooth.packed γ
  have hw := (Real.rpow_pos_of_pos h.pos (power α)).le
  have hh := (jet β (A ∘ state q) x).le_opNorm (jet γ (gradient (state q)) x)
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

include hextra in
theorem lower_terms_core :
    m ^ power α * ‖terms 1 α (A ∘ state q) (gradient (state q)) x‖ ≤
      (2:ℝ)^N * pairCost U P * (T + lossTerm q N m x) := by
  rw [terms,mul_assoc ((2:ℝ)^N)]
  refine sum_splits (Hierarchy.below hα).le _ h.pos
    (mul_nonneg (pairCost_nonneg h.nonneg hp) (add_nonneg ht h.loss_nonneg)) ?_
  intro β γ he
  have hb := (Commutator.order_of_split he).1
  by_cases hh : 2 ≤ β.length
  · exact h.many_hits_core hα ht hy hp hc he hh
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (show β.length = 1 by omega)
  exact h.one_hit_core hα ht hy hp hc hextra he

include hextra in
theorem lower_error_core (hf : Tame (N-1) m T P (f ∘ state q) x) :
    m ^ power α * ‖error α A f (state q) x‖ ≤
      lowerCost N U P * (T + lossTerm q N m x) := by
  have hlen : α.length ≤ N-1 := by have := Hierarchy.below hα; omega
  have hforcing := (hf α hlen).high (lower_pos hα)
  rw [error, lowerCost]
  exact gain_sub (Real.rpow_pos_of_pos h.pos _).le
    (hforcing.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.loss_nonneg) hp))
    (h.lower_terms_core hα ht hy hp hc hextra)

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.Data.lower_error_core
