import MHDFourCusp.RecoveryProductSlice

/-!
# All volume sources left by normal recovery

The short products, including the source of the recovered row, are
bounded by the original weighted squares. For the retained singleton
we used the spatial slope estimate and the exact time count. The final
bound is uniform as the spatial minimum tends to zero.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube μ)
open Hierarchy (sliceSup)
open StripNorm (topWords mem_topWords)

def topCost (N : ℕ) (U P B M L C D : ℝ) :=
  fineFactor M L * (reducedCost N U P ^ 2 +
    hitFactor N B C D * ((N:ℝ) * rowCost N U P ^ 2)) +
    TopTest.Jet.roughCost (Fin 2) M L * (8 * rowCost N U P ^ 2)

theorem topCost_nonneg (N : ℕ) (U P B M L C D : ℝ) : 0 ≤ topCost N U P B M L C D := by
  have hf := fineFactor_nonneg M L
  have hr := TopTest.Jet.roughCost_nonneg (Fin 2) M L
  unfold topCost hitFactor
  positivity

variable {q : Chart} {N : ℕ} {U S P t : ℝ} {α : Word} {i : Index}
  {K : Set Q} {u : State} {r R δ B M L C D c₀ : ℝ} {cut : ℝ → ℝ} {b : Box}

namespace Uniform
variable (a : Uniform q.e K N (max U (max R S)) P)
  (g : Bounds q.e u r R δ B M L C K) (h : Tube b q cut u r R D c₀)
include a g h

theorem reduced_mass (ht : t ∈ Icc b.start b.stop) (hn : 1 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hα : α.length = N) (hp : 1 ≤ power α) :
    adjusted b q N α t * b.mass (reducedSq q α) t ≤
      reducedCost N (max U (max R S)) P ^ 2 * Hierarchy.direct b q N t := by
  rw [adjusted_eq b q t hα]
  exact mass_le_direct h ht (reduced_joint h.toStrip α)
    (fun z hz => (slice_data h ht ha hs hz).reduced_sq (a.at_slice g h ht ha hs hz) hn hα hp)

theorem lower_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hα : α.length = N) (hp : 1 ≤ power α) (hi : i ∈ α) :
    adjusted b q N α t * b.mass (lowerSq q (α.erase i)) t ≤
      rowCost N (max U (max R S)) P ^ 2 * Hierarchy.direct b q N t := by
  rw [adjusted_eq b q t hα]
  exact mass_le_direct h ht (lower_joint h.toStrip _)
    (fun z hz => (slice_data h ht ha hs hz).shorter_sq (a.at_slice g h ht ha hs hz) hn hα hp hi)

theorem shorter_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hα : α.length = N) (hp : 1 ≤ power α) :
    adjusted b q N α t * shorter b q α t ≤
      (N:ℝ) * rowCost N (max U (max R S)) P ^ 2 * Hierarchy.direct b q N t := by
  have he : (∑ i ∈ α.toFinset, (α.count i:ℝ)) = N := by
    refine (Finset.sum_subset (Finset.subset_univ α.toFinset) ?_).trans
      ((count_sum α).trans (by rw [hα]))
    exact fun i _ hi => by simp [List.count_eq_zero_of_not_mem (List.mem_toFinset.not.mp hi)]
  rw [shorter,Finset.mul_sum,← he,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm,mul_assoc (α.count i:ℝ)]
  exact mul_le_mul_of_nonneg_left (a.lower_mass g h ht hn ha hs hα hp (List.mem_toFinset.mp hi))
    (Nat.cast_nonneg _)

theorem rough_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) (hα : α ∈ topWords Index N) :
    Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t) ≤
      TopTest.Jet.roughCost (Fin 2) M L *
        (8 * rowCost N (max U (max R S)) P ^ 2) * Hierarchy.direct b q N t := by
  let A := TopTest.Jet.roughCost (Fin 2) M L
  have hf := (h.rough_joint α).mass_le ((Hierarchy.source_joint h α).const_mul A)
    (fun s ht z hz => rough_le g (h.smooth s ht z hz)
      (g.in_domain (h.close s ht z hz) (h.bounded s ht z hz))
      (h.upper s ht z hz) (hn.trans_eq (mem_topWords.mp hα).symm)) ht
  rw [b.mass_const_mul] at hf
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le) (h.weight_nonneg ht N α)).trans ?_
  rw [← Hierarchy.top_weight b q hα]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (a.error_mass g h ht hn ha hs (Finset.mem_union_right _ hα))
    (TopTest.Jet.roughCost_nonneg (Fin 2) M L) |>.trans_eq (mul_assoc _ _ _).symm)
  unfold A
  ring

/-- One top word. The value equation and the collar flux are separate
terms of the energy inequality. -/
theorem top_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hp : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hα : α ∈ topWords Index N) :
    fineRest b q N B M L C D α t +
      Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t) ≤
      topCost N (max U (max R S)) P B M L C D * Hierarchy.direct b q N t := by
  have he := mem_topWords.mp hα
  have hu := threshold hp he
  rw [topCost,add_mul]
  refine add_le_add ?_ (a.rough_mass g h ht hn ha hs hα)
  rw [fineRest,mul_assoc (fineFactor M L),add_mul,mul_assoc (hitFactor N B C D)]
  refine mul_le_mul_of_nonneg_left (add_le_add (a.reduced_mass g h ht (by omega) ha hs he hu)
    (mul_le_mul_of_nonneg_left (a.shorter_mass g h ht hn ha hs he hu) ?_))
      (fineFactor_nonneg M L)
  unfold hitFactor
  positivity

end Uniform
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
