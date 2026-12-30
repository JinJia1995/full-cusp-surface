import MHDFourCusp.TiltedSpatialCombine

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)
open SmallFrozen (scaleCoeff)

theorem spatial_pairing_on_pulled_words
    (q : Chart) (F : Point → Point) (x : Point)
    (c : SmallFrozen.Coeff) (ε : ℝ) (f r : Rows)
    {N : ℕ} {m C : ℝ} {α : Word} {i : Index}
    (he : 0 < ε) (he1 : ε ≤ 1) (hm : 0 < m) (hmin : m ≤ q.J (F x))
    (hJ : q.J (F x) ≤ 1) (ha : α.length = N) (hi : i ∈ α) (hC : 0 ≤ C)
    (hfg : ‖frozenFineTest c f‖ ≤ C * ‖pulledBasePart q F α i x‖)
    (hfr : ‖frozenFineTest c r‖ ≤ C * (Real.sqrt (q.J (F x)) * ‖pulledStatePart q F α i x‖))
    (hrg : ‖frozenRoughTest c f‖ ≤ C * ‖pulledBasePart q F α i x‖)
    (hrr : ‖frozenRoughTest c r‖ ≤ C * ‖pulledStatePart q F α i x‖)
    (A : LocalEnergy.Form State) :
    let d := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    let f₀ := frozenFineTest (scaleCoeff ε c) d
    let r₀ := frozenRoughTest (scaleCoeff ε c) d
    let B := 4*C*pulledSize q F N m x
    m ^ (2*power α + 3/5) * Coupling.square A f₀.1 f₀.2 ≤ 3 * ‖A‖ * B^2 ∧
    m ^ (2*power α + 8/5) * (q.J (F x) * Coupling.square A r₀.1 r₀.2) ≤
      3 * ‖A‖ * (m * B^2) := by
  dsimp only
  obtain ⟨hG,hX⟩ := pulled_singleton_pools q F x hm hmin hJ ha hi
  have hw := (Real.rpow_pos_of_pos hm (power α + 3/10)).le
  have h := actual_weighted_of_pools c ε f r he he1 hw hJ hC hG hX hfg hfr hrg hrr
  dsimp only at h
  rw [mul_add] at h
  have hf := (le_add_of_nonneg_right (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))).trans h
  have hr := (le_add_of_nonneg_left (mul_nonneg hw (norm_nonneg _))).trans h
  exact frozen_cut_squares A _ _ hm (hm.le.trans hmin) hf hr

end MHDFourCusp.MHD.PressureWord.Recovery.Product
