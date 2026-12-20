import SymbolJets

/-!
# The transverse polarization identity

Differentiate M R = 0 at fixed state in a single slope direction.
The derivative of M contributes −Cᵢ, which moves to the other side
of the identity. Only the germ of the kernel equation is used.
-/

namespace Cusp.Normal.Symbols

open Frame
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Symbols ι E} {z : Q ι E}

theorem RegularAt.polar (h : b.RegularAt z) (hm : b.ShiftedAt z)
    (hk : ∀ᶠ p in 𝓝 (uk z), b.M p (b.R p) = 0) (i : ι) :
    (b.coeff z).M ((b.coeff z).Ri i) = (b.coeff z).C i (b.coeff z).R := by
  have he : (fun p => b.M p (b.R p)) =ᶠ[𝓝 (uk z)] (fun _ => (0 : E)) := hk
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (h.M.differentiableAt (by simp))
    (h.R.differentiableAt (by simp)), fderiv_const] at hd
  have hi := DFunLike.congr_fun hd (slopeDirection E i)
  change b.M (uk z) (fderiv ℝ b.R (uk z) (0, Pi.single i 1)) +
    fderiv ℝ b.M (uk z) (0, Pi.single i 1) (b.R (uk z)) = 0 at hi
  have hs : (∑ j, (Pi.single i 1 : ι → ℝ) j • (b.coeff z).C j) = (b.coeff z).C i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h.matrix_slope hm, hs, ContinuousLinearMap.neg_apply, ← sub_eq_add_neg] at hi
  exact sub_eq_zero.mp hi

end Cusp.Normal.Symbols
