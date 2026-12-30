import MHDFourCusp.TiltedLowerNonJ

/-!
# The normal square in the lower tilted current

Complete the square in the metric A(·, L ·). The two time forms are
compared only on the source. The part reserved for the normal derivative
of the multiplier keeps its physical coefficient.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

private theorem inverse_young (A : LocalEnergy.Form State) (L : Mat)
    (hs : ∀ v w, A w (L v) = A v (L w)) (hp : ∀ w, 0 ≤ A w (L w))
    (V Y : State) {δ : ℝ} (hδ : 0 < δ) :
    δ * |2 * A V (L Y)| ≤ δ^2 * A V (L V) + A Y (L Y) := by
  have h₁ := hp (δ • V - Y)
  have h₂ := hp (δ • V + Y)
  simp only [map_sub, map_add, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hs V Y] at h₁ h₂
  rw [show δ * |2 * A V (L Y)| = |δ * (2 * A V (L Y))| by rw [abs_mul δ, abs_of_pos hδ]]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem lower_nonJ_dual_source (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (L : Mat) (hR : ∀ v, f.lowerClockMatrix p a (L v) = v) (E : State) :
    let K := f.lowerClockMatrix p a
    let N₀ := K - f.m p • f.M p
    f.A p (N₀ E) (L (N₀ E)) ≤ 6 * ‖f.A p‖ * ‖E‖^2 := by
  intro K N₀
  have hA : f.A p E E ≤ ‖f.A p‖ * ‖E‖^2 := by
    have h := (f.A p).le_opNorm₂ E E
    rw [Real.norm_eq_abs, mul_assoc, ← sq] at h
    exact (le_abs_self _).trans h
  have h₁ := f.lower_time_form_dual_bound p a hu hs ha hm L hR E
  have h₂ := (f.lower_time_form_order p a hu hs ha hm E).2
  have h₃ := f.lowerClockMatrix_upper p a hu hs ha E
  change f.A p (N₀ E) (L (N₀ E)) ≤ (17/9 : ℝ) * f.A p (N₀ E) E at h₁
  change f.A p (N₀ E) E ≤ (17/9 : ℝ) * f.A p (K E) E at h₂
  change f.A p (K E) E ≤ (23/16 : ℝ) * f.A p E E at h₃
  linarith only [h₁,h₂,h₃,hA,mul_nonneg (norm_nonneg (f.A p)) (sq_nonneg ‖E‖)]

/-- A vector in the image of M can be tested before applying M to it.
There is no inverse spacing and no norm bound on the inverse clock. -/
theorem lower_nonJ_absorb (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (z E : State) {u δ B : ℝ} (hu₀ : 0 ≤ u) (hδ : 0 < δ) (hb : u * ‖E‖ ≤ B) :
    let K := f.lowerClockMatrix p a
    let N₀ := K - f.m p • f.M p
    let L := Ring.inverse K
    let V := f.M p z
    u^2 * |2 * f.A p (N₀ z) (L (f.M p E))| ≤
      δ * (u^2 * f.A p V (L V)) + (6 * ‖f.A p‖ / δ) * B^2 := by
  intro K N₀ L V
  have hR (w : State) : K (L w) = w :=
    (f.lowerClockMatrix_ringInverse p a hu hs ha w).2
  have hL (w : State) : L (K w) = w :=
    (f.lowerClockMatrix_ringInverse p a hu hs ha w).1
  have hswap : f.A p (N₀ z) (L (f.M p E)) = f.A p V (L (N₀ E)) :=
    (f.lower_nonJ_pair_adjoint p a hu L hR hL z E).symm
  have hsymm (v w : State) : f.A p w (L v) = f.A p v (L w) :=
    (metric_comm _ _ _).trans (f.lower_inverse_metric_adj p a hu L hR v w)
  have hpos (w : State) : 0 ≤ f.A p w (L w) :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg hu w)).trans
      (f.lowerClockInverse_damping p a hu hs ha L hR w)
  have h₀ := inverse_young (f.A p) L hsymm hpos V (N₀ E) hδ
  have h₁ := h₀.trans (add_le_add_left
    (f.lower_nonJ_dual_source p a hu hs ha hm L hR E) _)
  have h₂ := pow_le_pow_left₀ (mul_nonneg hu₀ (norm_nonneg E)) hb 2
  rw [hswap]
  apply le_of_mul_le_mul_left _ hδ
  calc
    _ = u^2 * (δ * |2 * f.A p V (L (N₀ E))|) := by ring
    _ ≤ u^2 * (δ^2 * f.A p V (L V) + 6 * ‖f.A p‖ * ‖E‖^2) :=
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = δ * (δ * (u^2 * f.A p V (L V))) + 6 * ‖f.A p‖ * (u * ‖E‖)^2 := by ring
    _ ≤ δ * (δ * (u^2 * f.A p V (L V))) + 6 * ‖f.A p‖ * B^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) _
    _ = _ := by field_simp [hδ.ne'] <;> ring

end MHDFourCusp.MHD.PressureEnergy.Fields
