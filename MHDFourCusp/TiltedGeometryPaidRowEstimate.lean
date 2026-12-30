import MHDFourCusp.TiltedGeometryPaidRowTime

/-! The two parts of the commutator have the same tame parameter.
Only the time slots in spatial singletons need the extra 3/10. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Eigen)
open Top.LowerMaterial
open scoped ContDiff

def geometryRowCost (N : ℕ) (U CF CO P Γ L B : ℝ) : ℝ :=
  rowSourceCost N U CF CO P Γ L B + N * ((L*B)*U)

theorem geometry_row_estimate (e : Eigen) (z : Point → Q) (g : Point → ℝ)
    (a : Point → Fin 2 → ℝ) (x : Point) (α : Word) (N : ℕ)
    {m T ε U CF CO P Γ L B : ℝ} {K : Set Q}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hα₀ : 0 < α.length) (hα : α.length ≤ N)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x)
    (hz : ContDiffAt ℝ ∞ z x) (hr : (symbols e).RegularAt (z x))
    (hK : z x ∈ K) (hc : RowComposition e N K U CF CO) (hzT : Tame N m T U z x)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) :
    let θ : Point → InterceptParam := fun y => (z y, g y, a y)
    ‖fderiv ℝ (tiltedCoeff e) (θ x)‖ ≤ L →
    (∀ i ∈ α, ‖step i θ x‖ ≤ B) →
    m ^ (power α + 3/10) *
      ‖normalizedSource e z g a x α ε -
        remainingTime α (tiltedCoeff e ∘ θ) (fun y => ε • z y) x‖ ≤
      geometryRowCost N U CF CO P Γ L B * (ε*T) := by
  intro θ hL' hB'
  let A := tiltedCoeff e ∘ θ
  let Y := fun y => ε • z y
  have hθ : ContDiffAt ℝ ∞ θ x := hz.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hYt := tame_const_scale z x N m T U ε hm he hz hzT
  have hY : ContDiffAt ℝ ∞ Y x := contDiffAt_const.smul hz
  have hmain := row_source_bound e z g a x α N hm hm₁ hT he he₁ hU hP hΓ hL hB hα₀ hα
    hg hgn ha hz hr hK hc hzT hMask hClock hL' hB'
  have htime := geometry_remaining_time A Y x α hm hm₁ hT (mul_nonneg he hU)
    (mul_nonneg hL hB) hα hY hYt
    (fun i hi => row_step_bound e θ x i hr hgn hθ hL' (hB' i hi))
  have hp : power α ≤ power α + 3/10 := le_add_of_nonneg_right (by norm_num)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hm.le _)).trans ?_
  rw [mul_add]
  exact (add_le_add (weaken hm hm₁ hp (norm_nonneg _) hmain) htime).trans_eq
    (by unfold geometryRowCost; ring)

theorem geometry_row_price {u C ε S J r : ℝ} (he : 0 < ε) (hj : 0 < J)
    (h : u * r ≤ C * (ε * (S / (ε * Real.sqrt J)))) :
    u * (Real.sqrt J * r) ≤ C * S := by
  have hs := Real.sqrt_pos_of_pos hj
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by field_simp; ring)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
