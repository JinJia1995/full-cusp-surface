import MHDFourCusp.RecoveryIntegral
import MHDFourCusp.PressureHierarchy

/-!
# The weight for a recovered derivative

Replacing a label by a time direction increases the time count by at
most one. The loss is at most μ^(-3/10) in norm, hence μ^(-3/5)
in the square. The fine source already carries the compensating power.
This leaves the existing state and geometry energies and the V and
compatibility sources of order N − 1.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube μ)
open Hierarchy (weighted positive)
open StripNorm (topWords mem_topWords)

def adjusted (b : Box) (q : Chart) (N : ℕ) (α : Word) (t : ℝ) :=
  Top.weight b q N α t * μ b q t ^ ((3:ℝ)/5)

/-- Both terms are part of the pressure hierarchy. -/
def control (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (Hierarchy.first b q) t + Top.total b q N t

def cost (M L : ℝ) := 3 * stateCost M L + 2 * geoCost M L

def shorter (b : Box) (q : Chart) (α : Word) (t : ℝ) :=
  ∑ i ∈ α.toFinset, (α.count i : ℝ) * b.mass (lowerSq q (α.erase i)) t

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R δ B M L C D c₀ t : ℝ}
  {K : Set Q} {α β : Word} {N : ℕ} {i : Index}

theorem removed (hi : i ∈ α) (ha : α.length = N) :
    (α.erase i).length + 1 = N ∧ (α.erase i).count none ≤ α.count none := by
  constructor
  · have hp := List.length_pos_of_mem hi
    rw [List.length_erase_of_mem hi]
    omega
  · by_cases he : i = none
    · subst i
      rw [List.count_erase_self]
      omega
    · rw [List.count_erase_of_ne (Ne.symm he)]

section Weights
variable (h : Tube b q cut u r R D c₀)
include h

theorem adjusted_nonneg (ht : t ∈ Icc b.start b.stop) (N : ℕ) (α : Word) :
    0 ≤ adjusted b q N α t :=
  mul_nonneg (h.weight_nonneg ht N α) (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le

theorem shift_weight (ht : t ∈ Icc b.start b.stop) (N : ℕ)
    (hp : β.count none ≤ α.count none) (j : Index) :
    adjusted b q N α t ≤ Top.weight b q N (j :: β) t := by
  have hc : (j :: β).count none ≤ α.count none + 1 := by
    rw [List.count_cons]
    split <;> omega
  have hle : Top.count (j :: β) ≤ Top.count α + 1 := by
    unfold Top.count
    exact_mod_cast hc
  unfold adjusted Top.weight
  rw [← Real.rpow_add (h.clock.pos t ht), Top.power_eq, Top.power_eq]
  apply Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht) (h.mu_le_one ht)
  linarith only [Weights.b_mono (Weights.s₀ 3) (le_refl (N:ℝ)) hle,
    (Weights.exchange_cost (Weights.s₀ 3) (N:ℝ) (Top.count α)).2]

theorem covered (ht : t ∈ Icc b.start b.stop) (hn : β.length + 1 = N)
    (hp : β.count none ≤ α.count none) (j : Index) :
    adjusted b q N α t * Top.energy b q (j :: β) t ≤ control b q N t ∧
    adjusted b q N α t * b.mass (Geometry.current q (j :: β) .t) t ≤ control b q N t := by
  have hw := shift_weight h ht N hp j
  have ha : j :: β ∈ topWords Index N := mem_topWords.mpr hn
  have hg := Hierarchy.first_nonneg h ht
  constructor
  · have hs : Top.weight b q N (j :: β) t * Top.energy b q (j :: β) t ≤ Top.total b q N t :=
      Finset.single_le_sum (f := fun γ => Top.weight b q N γ t * Top.energy b q γ t)
        (fun γ _ => mul_nonneg (h.weight_nonneg ht N γ) (h.energy_nonneg ht γ)) ha
    exact ((mul_le_mul_of_nonneg_right hw (h.energy_nonneg ht _)).trans hs).trans
      (le_add_of_nonneg_left (Hierarchy.positive_sum h ht hg))
  · have hh : b.mass (Geometry.current q (j :: β) .t) t ≤ Hierarchy.first b q (j :: β) t :=
      le_add_of_nonneg_left (PressureEnergy.Box.mass_nonneg (fun _ _ _ _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)) ht)
    have he : Top.weight b q N (j :: β) t =
        μ b q t ^ (2 * StripNorm.lowPower 3 none (j :: β)) := by
      unfold StripNorm.lowPower
      rw [List.length_cons, hn]
      rfl
    have hs : Top.weight b q N (j :: β) t * Hierarchy.first b q (j :: β) t ≤
        weighted b q (positive N) (Hierarchy.first b q) t := by
      rw [he]
      exact Finset.single_le_sum (f := fun γ => μ b q t ^ (2 * StripNorm.lowPower 3 none γ)
        * Hierarchy.first b q γ t)
        (fun γ _ => mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le (hg γ))
        (Finset.mem_union_right _ ha)
    exact ((mul_le_mul_of_nonneg_left hh (adjusted_nonneg h ht N α)).trans
      (mul_le_mul_of_nonneg_right hw (hg _))).trans
        (hs.trans (le_add_of_nonneg_right (h.total_nonneg ht N)))

end Weights

namespace Bounds

variable (g : Bounds q.e u r R δ B M L C K) (h : Tube b q cut u r R D c₀)
include g h

/-- The contribution with one removed derivative. The first term on
the right uses only order N energies. The source still has order |β|. -/
theorem normal_weighted (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop)
    (hn : β.length + 1 = N) (hp : β.count none ≤ α.count none) :
    adjusted b q N α t * b.mass (normalSq q β) t ≤
      B^2 * (cost M L * control b q N t + adjusted b q N α t * b.mass (lowerSq q β) t) := by
  let w := adjusted b q N α t
  have hu := covered h ht hn hp
  have h₁ : w * (Top.energy b q (none :: β) t + ∑ i, Top.energy b q (sideIndex i :: β) t)
      ≤ 3 * control b q N t := by
    rw [Fin.sum_univ_two]
    unfold w
    linarith only [(hu none).1, (hu (sideIndex 0)).1, (hu (sideIndex 1)).1]
  have h₂ : w * (∑ i, b.mass (Geometry.current q (sideIndex i :: β) .t) t)
      ≤ 2 * control b q N t := by
    rw [Fin.sum_univ_two]
    unfold w
    linarith only [(hu (sideIndex 0)).2, (hu (sideIndex 1)).2]
  refine (mul_le_mul_of_nonneg_left (g.normal_mass h hs ht β) (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ (B^2), mul_add, cost]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₁ g.stateCost_pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ g.geoCost_pos.le
  unfold w at h₃ h₄
  linarith only [h₃,h₄]

/-- Cauchy–Schwarz counts the multiplicities of the hits. A letter not
present in α contributes no source, even at the last order. -/
theorem hit_weighted (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop)
    (ha : α.length = N) :
    adjusted b q N α t * b.mass (hitSq q α) t ≤
      (N:ℝ) * (C * D)^2 * B^2 * ((N:ℝ) * (cost M L * control b q N t) +
        adjusted b q N α t * shorter b q α t) := by
  let w := adjusted b q N α t
  let A := cost M L * control b q N t
  have he : (∑ i, (α.count i : ℝ) * b.mass (lowerSq q (α.erase i)) t) = shorter b q α t := by
    refine (Finset.sum_subset (Finset.subset_univ α.toFinset) ?_).symm
    intro i _ hi
    simp [List.count_eq_zero_of_not_mem (List.mem_toFinset.not.mp hi)]
  have hh (i : Index) : (α.count i : ℝ) * (w * b.mass (normalSq q (α.erase i)) t) ≤
      B^2 * ((α.count i : ℝ) * A + w * ((α.count i : ℝ) * b.mass (lowerSq q (α.erase i)) t)) := by
    by_cases hi : i ∈ α
    · obtain ⟨hn,hp⟩ := removed hi ha
      refine (mul_le_mul_of_nonneg_left (g.normal_weighted h hs ht hn hp)
        (Nat.cast_nonneg (α.count i))).trans_eq ?_
      unfold w A
      ring
    · simp [List.count_eq_zero_of_not_mem hi]
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    count_sum, ha, ← Finset.mul_sum, he] at hh'
  have hm := g.hit_mass h ht α
  rw [ha] at hm
  refine (mul_le_mul_of_nonneg_left hm (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ ((N:ℝ) * (C * D)^2), mul_assoc ((N:ℝ) * (C * D)^2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hh'
  exact mul_left_comm _ _ _

end Bounds
end MHDFourCusp.MHD.PressureWord.Recovery
end
