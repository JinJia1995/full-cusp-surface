import MHDFourCusp.EntranceTimeIntercept

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)

def interceptChange (c : TimeCoeff) (a a' : Fin 2 → ℝ)
    (C' : Fin 2 → State →L[ℝ] State) (L L' V' : State)
    (ρ' j : ℝ) (k : Fin 2 → ℝ) : Block :=
  (-(∑ i, (a' i • c.C i L + a i • (C' i L + c.C i L'))),
    (fun i => a' i • (L + j • c.V) + a i • (L' + j • V')),
    (fun i => ρ' * k i))

/-- The derivative of the actual fine time intercept along a chart
line. The word is fixed, and the inverse lapse is constant to first
order in this direction. -/
theorem time_intercept_line_rule
    (e : Eigen) (z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (w : Q) (s : ℝ) (a' : Fin 2 → ℝ)
    (C' : Fin 2 → State →L[ℝ] State) (L' V' : State) (ρ' : ℝ)
    (hg : HasDerivAt (fun r => (g r)⁻¹) 0 s)
    (ha : ∀ i, HasDerivAt (fun r => a r i) (a' i) s)
    (hC : ∀ i, HasDerivAt (fun r => ((symbols e).coeff (z r)).C i) (C' i) s)
    (hL : HasDerivAt (fun r => ∑ j, (StripNorm.column w).k j •
      ((symbols e).coeff (z r)).Ri j) L' s)
    (hV : HasDerivAt (fun r => ((symbols e).coeff (z r)).V) V' s)
    (hρ : HasDerivAt (fun r => clockρ ((symbols e).coeff (z r)) (a r)) ρ' s) :
    let c := (symbols e).coeff (z s)
    let h := StripNorm.column w
    let L := ∑ j, h.k j • c.Ri j
    HasDerivAt (fun r => actualTimeFine e (atSpacing (z r) 0) (g r) (a r) w)
      ((g s)⁻¹ • interceptChange c (a s) a' C' L L' V' ρ' h.j h.k) s := by
  let h := StripNorm.column w
  let c := fun r => (symbols e).coeff (z r)
  let L := fun r => ∑ j, h.k j • (c r).Ri j
  have hv (i : Fin 2) := ((ha i).smul ((hC i).clm_apply hL)).congr_deriv (add_comm _ _)
  have hc (i : Fin 2) := ((ha i).smul (hL.add (hV.const_smul h.j))).congr_deriv (add_comm _ _)
  have hk (i : Fin 2) := hρ.mul_const (h.k i)
  have hrow := ((HasDerivAt.sum (u := Finset.univ) fun i _ => hv i).neg).prodMk
    ((hasDerivAt_pi.mpr hc).prodMk (hasDerivAt_pi.mpr hk))
  have hval := hg.smul hrow
  have he := hval.congr_of_eventuallyEq (Eventually.of_forall
    fun r => actual_time_intercept_rows e (z r) (g r) (a r) w)
  simpa only [interceptChange, zero_smul, add_zero, c, L, h] using he

/-- The state image kills the common a- and L-hits exactly, once the
two fine slots are combined. A C-hit still carries the geometric
slope factor in L. -/
theorem intercept_change_state_image (c : TimeCoeff) (a a' : Fin 2 → ℝ)
    (C' : Fin 2 → State →L[ℝ] State) (L L' V' : State)
    (ρ' j : ℝ) (k : Fin 2 → ℝ) :
    Coupling.imageZ c (pieces (interceptChange c a a' C' L L' V' ρ' j k)) =
      c.M (∑ i, (a' i • c.C i (j • c.V) + a i • c.C i (j • V') -
        a i • C' i L)) := by
  let T := fun i : Fin 2 => a' i • c.C i L + a i • (C' i L + c.C i L')
  let S := fun i : Fin 2 => c.C i (a' i • (L + j • c.V) + a i • (L' + j • V'))
  let U := fun i : Fin 2 => a' i • c.C i (j • c.V) + a i • c.C i (j • V') - a i • C' i L
  have he (i : Fin 2) : S i = T i + U i := by
    simp only [S, T, U, map_add, map_smul, smul_add]
    abel
  change c.M (-(∑ i, T i) + ∑ i, S i) = c.M (∑ i, U i)
  simp only [he, Finset.sum_add_distrib, neg_add_cancel_left]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
