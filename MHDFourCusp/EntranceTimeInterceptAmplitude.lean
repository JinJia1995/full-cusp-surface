import MHDFourCusp.EntranceTimeInterceptDerivative
import MHDFourCusp.EntranceFineTests

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open scoped ContDiff

def interceptGeometry (w : Q) : Q := (w.1,w.2.1,0)

theorem intercept_value_geometry (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    actualTimeFine e (atSpacing z 0) g a w =
      actualTimeFine e (atSpacing z 0) g a (interceptGeometry w) := by
  rw [actual_time_intercept_rows,actual_time_intercept_rows]
  rfl

theorem intercept_fine_scale (e : Eigen) (z : Q) (g ε : ℝ) (a : Fin 2 → ℝ) (w : Q)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    actualTimeFine (e.scaled ε) (atSpacing (SmallFrozen.scaleQ ε z) 0) g a w =
      scaleBlock ε 1 (actualTimeFine e (atSpacing z 0) g a w) := by
  let c := (symbols e).coeff z
  let d := SmallFrozen.scaleCoeff ε c
  let u := StripNorm.column w
  let L := ∑ i, u.k i • c.Ri i
  have hL : (∑ i, u.k i • d.Ri i) = ε • L := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change u.k i • ε • c.Ri i = ε • u.k i • c.Ri i
    exact smul_comm _ _ _
  rw [actual_time_intercept_rows,actual_time_intercept_rows,SmallFrozen.coeff_scale he hr]
  change g⁻¹ • (-clockC d a (∑ i, u.k i • d.Ri i),
    (fun i => a i • ((∑ j, u.k j • d.Ri j) + u.j • d.V)), (fun i => clockρ d a * u.k i)) = _
  have hc : clockC d a = clockC c a := rfl
  have hρ : clockρ d a = clockρ c a := rfl
  have hV : d.V = ε • c.V := rfl
  rw [hL,hc,hρ,hV,map_smul,← smul_neg,map_smul]
  congr 1
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      change a i • (ε • L + u.j • ε • c.V) = ε • (a i • (L + u.j • c.V))
      simp only [smul_add,smul_smul]
      congr 2 <;> ring
    · simp [scaleBlock, c, L, u]

theorem intercept_test_scale (c : SmallFrozen.Coeff) (ε : ℝ) (r : Block) :
    frozenFineCLM (SmallFrozen.scaleCoeff ε c) (scaleBlock ε 1 r) =
      ε • frozenFineCLM c r := by
  let R : Rows := (0,r,0)
  have h := row_frozen_fine_scale ε ε 1 (one_mul ε) c R
  simpa only [← frozenFineCLM_apply] using h

/-- The normalized intercept sees only the spacing and slope jets.
After applying the actual frozen test the entire coefficient
derivative retains the prefactor ε, without a spacing denominator. -/
theorem intercept_tested_normalized_deriv
    (e : Eigen) (c : SmallFrozen.Coeff) (z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (w : Q) (s ε : ℝ) (he : ε ≠ 0)
    (hr : ∀ᶠ r in 𝓝 s, (symbols e).RegularAt (z r))
    {d : Block}
    (hd : HasDerivAt (fun r => actualTimeFine e (atSpacing (z r) 0) (g r) (a r)
      (interceptGeometry w)) d s) :
    HasDerivAt (fun r => frozenFineCLM (SmallFrozen.scaleCoeff ε c)
      (actualTimeFine (e.scaled ε) (atSpacing (SmallFrozen.scaleQ ε (z r)) 0) (g r) (a r) w))
      (ε • frozenFineCLM c d) s := by
  have hd' := ((frozenFineCLM c).hasFDerivAt.comp_hasDerivAt s hd).const_smul ε
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [hr] with r hreg
  simp only [intercept_fine_scale e (z r) (g r) ε (a r) w he hreg,intercept_test_scale,Function.comp_apply]
  rw [intercept_value_geometry e (z r) (g r) (a r) w]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.intercept_tested_normalized_deriv
