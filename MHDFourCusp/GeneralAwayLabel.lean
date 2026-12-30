import MHDFourCusp.GeneralReserve

/-!
# A very small spacing in the terminal window forces a label in the cusp interval
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Endpoint
open Set Filter Topology Localization
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {d : P → Profile} {S : Set ℝ} {η K D r : ℝ}

theorem short_label (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (hk : Continuous fun p => (d p).k) (c : ∀ p, (d p).Control S η K)
    (hη : 0 < η) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p (s a J : ℝ),
      let u := d p
      a ∈ S → |s-u.time ε| ≤ 1 → u.Spacing D ε s a J → J < ε^18 →
        a ∈ Icc (u.a₀-r) (u.a₀+r) := by
  have hl := (lower_cont ht hσ η K D 1).comp (continuous_snd (X := ℝ))
  have small := uniform_lt (((continuous_fst.pow 18).add (continuous_fst.mul
    (hk.comp continuous_snd))).add (hl.mul (continuous_fst.pow 2)))
    (continuous_const (y := η/2*r^2)) (fun p => by
      simpa using mul_pos (half_pos hη) (sq_pos_of_ne_zero hr.ne'))
  filter_upwards [small,self_mem_nhdsWithin] with ε bound he p s a J u ha hs approx tiny
  have hε : 0 < ε := he
  have low := (c p).lower ha hε rfl hs approx
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 (mul_pos hε u.k_pos).le
  have h : |a-u.a₀| < r := by
    by_contra! missed
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le missed 2) (half_pos hη).le
    have fee : ε^18+ε*u.k+u.lowerCost η K D 1*ε^2 < η/2*r^2 := bound p
    change η/2 * |a-u.a₀|^2 - ε*u.k*(s-u.time ε) - u.lowerCost η K D 1*ε^2 ≤ J at low
    linarith only [low,hp,hq,fee,tiny]
  exact ⟨by linarith only [(abs_lt.mp h).1],by linarith only [(abs_lt.mp h).2]⟩

end MHDFourCusp.MHD.General.Endpoint
end
#print axioms MHDFourCusp.MHD.General.Endpoint.short_label
