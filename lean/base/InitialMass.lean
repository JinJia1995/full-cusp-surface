import ConeStrip

/-!
# The initial spatial mass of two Cauchy solutions

The trace fixes the physical values on the initial cell. Each spatial
direction lies in the image of its coordinate map, so the trace also
determines every spatial derivative on the closed cell. We can thus
evaluate the initial mass directly on the prescribed data.
-/
namespace Cusp.Reg.Region
open Entry Strip Set
open scoped ContDiff

variable {D : Type*} {κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {R : Region e t o L E k N B} {U V f g : D → E}

theorem Cauchy.mass_eq [DecidableEq κ] [Fintype κ] (u : R.Cauchy f U) (v : R.Cauchy g V)
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mass e t N R.lo R.up o L U V R.start = mass e t N R.lo R.up o L f g R.start := by
  have eq (z : Icc R.lo R.up) :
      spatialDensity e t N U V (o R.start + L z.val) =
      spatialDensity e t N f g (o R.start + L z.val) := by
    refine Finset.sum_congr rfl ?_
    intro α ha
    have ht := (Cell.mem_spatialWords.mp ha).2
    rw [slice_words_Icc (o := o R.start) span u.smooth hf R.chart.widths u.trace α ht z.val z.property,
      slice_words_Icc (o := o R.start) span v.smooth hg R.chart.widths v.trace α ht z.val z.property]
  unfold mass
  simp only [eq]

theorem Cauchy.live {i : Fin (n+1)} (u : R.Cauchy f U) (v : R.Cauchy g V)
    (ref : R.Reference V)
    (left : Cone.Transverse R.lo R.up o L i R.start R.stop U U)
    (right : Cone.Transverse R.lo R.up o L i R.start R.stop V V) :
    Live R i U V := by
  refine ⟨⟨u.smooth,v.smooth,u.solves,v.solves,ref.margin,ref.ref⟩,?_⟩
  intro s hs j hj z w pair
  exact ⟨(left s hs j hj z w pair).1,(right s hs j hj z w pair).1⟩

end Cusp.Reg.Region
