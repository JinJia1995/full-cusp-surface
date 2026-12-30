import MHDFourCusp.RecoveryProduct
import MHDFourCusp.RecoveryUnitSource

/-! Localize the volume estimates to the actual compact pressure prefix.
The source-square unit constant is independent of the label norm. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open Top (Tube μ)
open Hierarchy (sliceSup)
open StripNorm (topWords mem_topWords)

variable {q : Chart} {N : ℕ} {U S P t : ℝ} {α : Word} {i : Index}
  {K : Set Q} {u : State} {r R B M L C D D₁ c₀ : ℝ} {cut : ℝ → ℝ} {b : Box}

namespace Uniform
variable (a : Uniform q.e K N (max U (max R S)) P)
  (hk : b.On (fun x => state q x ∈ K))
  (h : Tube b q cut u r R D₁ c₀)
include a hk h

theorem at_slice_units (ht : t ∈ Icc b.start b.stop)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    Coefficients q N (μ b q t) P (event t z) :=
  a rfl (hk t ht z hz) (slice_data h ht ha hs hz)

theorem error_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) (hα : α ∈ Hierarchy.positive N) :
    μ b q t ^ ((8:ℝ)/5) * (Hierarchy.w b q α t * b.mass (Hierarchy.sourceSq q α) t) ≤
      (8 * rowCost N (max U (max R S)) P ^ 2) * Hierarchy.direct b q N t := by
  obtain ⟨hn',hl⟩ := (Hierarchy.mem_positive (by omega : 0 < N)).mp hα
  rw [← mul_assoc]
  refine mass_le_direct h ht (Hierarchy.source_joint h α) ?_
  intro z hz
  exact (slice_data h ht ha hs hz).source_sq (a.at_slice_units hk h ht ha hs hz) hn' hl

theorem error_sum_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) :
    μ b q t ^ ((8:ℝ)/5) * Hierarchy.errorSum b q N t ≤
      errorCost N (max U (max R S)) P * Hierarchy.direct b q N t := by
  rw [Hierarchy.errorSum,Hierarchy.weighted,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun α hα => a.error_mass_units hk h ht hn ha hs hα)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,errorCost,← mul_assoc]

theorem reduced_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 1 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hα : α.length = N) (hp : 1 ≤ power α) :
    adjusted b q N α t * b.mass (reducedSq q α) t ≤
      reducedCost N (max U (max R S)) P ^ 2 * Hierarchy.direct b q N t := by
  rw [adjusted_eq b q t hα]
  exact mass_le_direct h ht (reduced_joint h.toStrip α)
    (fun z hz => (slice_data h ht ha hs hz).reduced_sq (a.at_slice_units hk h ht ha hs hz) hn hα hp)

theorem lower_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hα : α.length = N) (hp : 1 ≤ power α) (hi : i ∈ α) :
    adjusted b q N α t * b.mass (lowerSq q (α.erase i)) t ≤
      rowCost N (max U (max R S)) P ^ 2 * Hierarchy.direct b q N t := by
  rw [adjusted_eq b q t hα]
  exact mass_le_direct h ht (lower_joint h.toStrip _)
    (fun z hz => (slice_data h ht ha hs hz).shorter_sq (a.at_slice_units hk h ht ha hs hz) hn hα hp hi)

theorem shorter_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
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
  exact mul_le_mul_of_nonneg_left (a.lower_mass_units hk h ht hn ha hs hα hp (List.mem_toFinset.mp hi))
    (Nat.cast_nonneg _)

variable (sources : Recovery.SourceOn b q M L)
include sources

theorem rough_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) (hα : α ∈ topWords Index N) :
    Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t) ≤
      TopTest.Jet.roughCost (Fin 2) M L *
        (8 * rowCost N (max U (max R S)) P ^ 2) * Hierarchy.direct b q N t := by
  let A := TopTest.Jet.roughCost (Fin 2) M L
  have hf := (h.rough_joint α).mass_le ((Hierarchy.source_joint h α).const_mul A)
    (fun s ht z hz => rough_le_source (h.smooth s ht z hz)
      (sources s ht z hz).1 (sources s ht z hz).2
      (h.upper s ht z hz) (hn.trans_eq (mem_topWords.mp hα).symm)) ht
  rw [b.mass_const_mul] at hf
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le) (h.weight_nonneg ht N α)).trans ?_
  rw [← Hierarchy.top_weight b q hα]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (a.error_mass_units hk h ht hn ha hs (Finset.mem_union_right _ hα))
    (TopTest.Jet.roughCost_nonneg (Fin 2) M L) |>.trans_eq (mul_assoc _ _ _).symm)
  unfold A
  ring

/-- One top word. The value equation and the collar flux are separate
terms of the energy inequality. -/
theorem top_mass_units (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    (hp : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hα : α ∈ topWords Index N) :
    fineRest b q N B M L C D α t +
      Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t) ≤
      topCost N (max U (max R S)) P B M L C D * Hierarchy.direct b q N t := by
  have he := mem_topWords.mp hα
  have hu := threshold hp he
  rw [topCost,add_mul]
  refine add_le_add ?_ (a.rough_mass_units hk h sources ht hn ha hs hα)
  rw [fineRest,mul_assoc (fineFactor M L),add_mul,mul_assoc (hitFactor N B C D)]
  refine mul_le_mul_of_nonneg_left (add_le_add (a.reduced_mass_units hk h ht (by omega) ha hs he hu)
    (mul_le_mul_of_nonneg_left (a.shorter_mass_units hk h ht hn ha hs he hu) ?_))
      (fineFactor_nonneg M L)
  unfold hitFactor
  positivity

end Uniform
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.Uniform.top_mass_units
