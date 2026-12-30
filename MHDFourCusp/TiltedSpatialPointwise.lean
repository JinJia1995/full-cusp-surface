import MHDFourCusp.TiltedFullResidualLine
import MHDFourCusp.TiltedFullFrozenBounds

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

theorem actual_pointwise_spatial_tests (q : Chart) (F : Point → Point) (x : Point)
    (c : SmallFrozen.Coeff) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (α : Word) (i : Index) {s dl dJ H : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols q.e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (b j) s)
    (hJd : HasDerivAt (fun t => (Z t).2.1.1) dJ s)
    (hJ : 0 ≤ (Z s).2.1.1) (hJ1 : (Z s).2.1.1 ≤ 1)
    (hdJ : |dJ| ≤ H * Real.sqrt (Z s).2.1.1) :
    let A := operator q.e (Z s)
    let D := fderiv ℝ (operator q.e) (Z s) w
    let ξG := pulledBasePart q F α i x
    let ξX := pulledStatePart q F α i x
    let f := fullChange A D (g s)⁻¹ dl (a s) b ξG
    let r := fullChange A D (g s)⁻¹ dl (a s) b ξX
    ∃ C : ℝ, 0 ≤ C ∧
      ‖frozenFineTest c f‖ ≤ C * ‖ξG‖ ∧
      ‖frozenFineTest c r‖ ≤ C * (Real.sqrt (Z s).2.1.1 * ‖ξX‖) ∧
      ‖frozenRoughTest c f‖ ≤ C * ‖ξG‖ ∧
      ‖frozenRoughTest c r‖ ≤ C * ‖ξX‖ := by
  dsimp only
  let ξG := pulledBasePart q F α i x
  let ξX := pulledStatePart q F α i x
  have h := fullFrozenBounds c (operator q.e (Z s)) (fderiv ℝ (operator q.e) (Z s) w)
    (unitOp q.e (Z s)) (fderiv ℝ (unitOp q.e) (Z s) w)
    (g s)⁻¹ dl (a s) b ξG ξX hJ hJ1 hdJ
  dsimp only at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hid := residual_fine_fullChange q.e Z g a ξX
    (pulled_state_part_normal q F α i x) (pulledStatePart_geometry q F α i x)
    hZ hr hg ha hJd
  dsimp only at hid
  rw [← hid, frozenFineCLM_apply] at h₂
  have combine {u v w r p Q' q' x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ p) (hz' : 0 ≤ z)
      (h₁ : u ≤ v*x) (h₂ : w ≤ r*p) (h₃ : q' ≤ y*x) (h₄ : Q' ≤ y*z) :
      ∃ C : ℝ, 0 ≤ C ∧ u ≤ C*x ∧ w ≤ C*p ∧ q' ≤ C*x ∧ Q' ≤ C*z := by
    let C := max 0 (max v (max r y))
    have hv : v ≤ C := (le_max_left v (max r y)).trans (le_max_right 0 _)
    have hr' : r ≤ C := (le_max_left r y).trans ((le_max_right v _).trans (le_max_right 0 _))
    have hy' : y ≤ C := (le_max_right r y).trans ((le_max_right v _).trans (le_max_right 0 _))
    exact ⟨C, le_max_left _ _, h₁.trans (mul_le_mul_of_nonneg_right hv hx),
      h₂.trans (mul_le_mul_of_nonneg_right hr' hz), h₃.trans (mul_le_mul_of_nonneg_right hy' hx),
      h₄.trans (mul_le_mul_of_nonneg_right hy' hz')⟩
  exact combine (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _) h₁ h₂ h₃ h₄

theorem actual_pointwise_spatial_squares (q : Chart) (F : Point → Point) (x : Point)
    (c : SmallFrozen.Coeff) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (α : Word) (i : Index) {s dl dJ H : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols q.e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (b j) s)
    (hJd : HasDerivAt (fun t => (Z t).2.1.1) dJ s)
    (hdJ : |dJ| ≤ H * Real.sqrt (Z s).2.1.1)
    (hmatch : (Z s).2.1.1 = q.J (F x))
    {ε m : ℝ} {N : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hN : α.length = N) (hi : i ∈ α) (Af : LocalEnergy.Form State) :
    let A := operator q.e (Z s)
    let D := fderiv ℝ (operator q.e) (Z s) w
    let f := fullChange A D (g s)⁻¹ dl (a s) b (pulledBasePart q F α i x)
    let r := fullChange A D (g s)⁻¹ dl (a s) b (pulledStatePart q F α i x)
    let row := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    let f₀ := frozenFineTest (SmallFrozen.scaleCoeff ε c) row
    let r₀ := frozenRoughTest (SmallFrozen.scaleCoeff ε c) row
    ∃ C : ℝ, 0 ≤ C ∧
      let B := 4*C*pulledSize q F N m x
      m ^ (2*power α + 3/5) * Coupling.square Af f₀.1 f₀.2 ≤ 3 * ‖Af‖ * B^2 ∧
      m ^ (2*power α + 8/5) * (q.J (F x) * Coupling.square Af r₀.1 r₀.2) ≤
        3 * ‖Af‖ * (m * B^2) := by
  dsimp only
  have h0 : 0 ≤ (Z s).2.1.1 := hmatch.symm ▸ (hm.le.trans hmin)
  have h1 : (Z s).2.1.1 ≤ 1 := hmatch.symm ▸ hJ1
  obtain ⟨C,hC,hfg,hfr,hrg,hrr⟩ :=
    actual_pointwise_spatial_tests q F x c Z g a α i hZ hr hg ha hJd h0 h1 hdJ
  rw [hmatch] at hfr
  exact ⟨C,hC,spatial_pairing_on_pulled_words q F x c ε _ _ hε hε1 hm hmin hJ1 hN hi
    hC hfg hfr hrg hrr Af⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
