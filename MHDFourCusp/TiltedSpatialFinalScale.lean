import MHDFourCusp.TiltedSpatialUniform

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Chart)
open SmallFrozen (scaleQ scaleCoeff)

/-- Uniform spatial square estimate retaining the amplitude of the geometry
test. All coefficient bounds are taken in the normalized eigenfamily. -/
theorem spatial_pairing_keep_amplitude
    (q : Chart) (F : Point → Point) (x : Point)
    (c : SmallFrozen.Coeff) (ε : ℝ) (f r : Rows)
    {N : ℕ} {m C : ℝ} {α : Word} {i : Index}
    (he : 0 < ε) (hm : 0 < m) (hmin : m ≤ q.J (F x))
    (hJ : q.J (F x) ≤ 1) (ha : α.length = N) (hi : i ∈ α) (hC : 0 ≤ C)
    (hfg : ‖frozenFineTest c f‖ ≤ C * ‖pulledBasePart q F α i x‖)
    (hfr : ‖frozenFineTest c r‖ ≤ C * (Real.sqrt (q.J (F x)) * ‖pulledStatePart q F α i x‖))
    (hrg : ‖frozenRoughTest c f‖ ≤ C * ‖pulledBasePart q F α i x‖)
    (hrr : ‖frozenRoughTest c r‖ ≤ C * ‖pulledStatePart q F α i x‖)
    (A : LocalEnergy.Form State) :
    let d := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    let f₀ := frozenFineTest (scaleCoeff ε c) d
    let r₀ := frozenRoughTest (scaleCoeff ε c) d
    let B := (1+ε)*C*pulledSize q F N m x
    m ^ (2*power α + 3/5) * Coupling.square A f₀.1 f₀.2 ≤ 3 * ‖A‖ * B^2 ∧
    m ^ (2*power α + 8/5) * (q.J (F x) * Coupling.square A r₀.1 r₀.2) ≤
      3 * ‖A‖ * (m * B^2) := by
  dsimp only
  let J := q.J (F x)
  let S := pulledSize q F N m x
  let w := m ^ (power α + 3/10)
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos hm _).le
  have hj : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
  have hj1 : Real.sqrt J ≤ 1 := by simpa using Real.sqrt_le_sqrt hJ
  obtain ⟨hG,hX⟩ := pulled_singleton_pools q F x hm hmin hJ ha hi
  have lift {a U : ℝ} (h : a ≤ C * U) (h' : w * U ≤ S) : w * a ≤ C * S := by
    calc
      _ ≤ w * (C * U) := mul_le_mul_of_nonneg_left h hw
      _ = C * (w * U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' hC
  have hfG := lift hfg hG
  have hfX := lift hfr hX
  have hrG : w * (Real.sqrt J * ‖frozenRoughTest c f‖) ≤ C * S := by
    apply (mul_le_mul_of_nonneg_left _ hw).trans (lift hrg hG)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj1 (norm_nonneg (frozenRoughTest c f))
  have hrX : w * (Real.sqrt J * ‖frozenRoughTest c r‖) ≤ C * S := by
    apply lift _ hX
    exact (mul_le_mul_of_nonneg_left hrr hj).trans (le_of_eq (by ring))
  have merge (G X : TestBlock) {v : ℝ} (hv : 0 ≤ v)
      (hG' : v * ‖G‖ ≤ C*S) (hX' : v * ‖X‖ ≤ C*S) :
      v * ‖ε • G + X‖ ≤ (1+ε)*C*S := by
    calc
      _ ≤ v * (‖ε • G‖ + ‖X‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hv
      _ = ε * (v * ‖G‖) + v * ‖X‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
        ring
      _ ≤ ε * (C*S) + C*S := add_le_add (mul_le_mul_of_nonneg_left hG' he.le) hX'
      _ = _ := by ring
  obtain ⟨hf,hr⟩ := actual_tested_split c ε he.ne' f r
  dsimp only at hf hr
  have hnF := merge _ _ hw hfG hfX
  have hnR := merge _ _ (mul_nonneg hw hj)
    (by simpa only [mul_assoc] using hrG) (by simpa only [mul_assoc] using hrX)
  rw [← hf] at hnF
  rw [← hr, mul_assoc] at hnR
  exact frozen_cut_squares A _ _ hm (hm.le.trans hmin) hnF hnR

theorem actual_uniform_spatial_squares_keep_amplitude (q : Chart) (F : Point → Point) (x : Point)
    (c : SmallFrozen.Coeff) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (α : Word) (i : Index) {s dl dJ H : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols q.e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (b j) s)
    (hJd : HasDerivAt (fun t => (Z t).2.1.1) dJ s)
    (hdJ : |dJ| ≤ H * Real.sqrt (Z s).2.1.1)
    (hmatch : (Z s).2.1.1 = q.J (F x))
    {K : ℝ} (hK : 1 ≤ K) (hH : 0 ≤ H) (hHK : H ≤ K)
    (hA : ‖operator q.e (Z s)‖ ≤ K)
    (hD : ‖fderiv ℝ (operator q.e) (Z s) w‖ ≤ K)
    (hU : ‖unitOp q.e (Z s)‖ ≤ K)
    (hV : ‖fderiv ℝ (unitOp q.e) (Z s) w‖ ≤ K)
    (hl : |(g s)⁻¹| ≤ K) (hdl : |dl| ≤ K)
    (hs : 1 + ∑ j, |a s j| ≤ K) (hb : ∑ j, |b j| ≤ K)
    (hf : ‖frozenFineCLM c‖ ≤ K) (hc : ‖frozenRoughCLM c‖ ≤ K)
    (hfin : ‖fine‖ ≤ K)
    {ε m : ℝ} {N : ℕ} (hε : 0 < ε) 
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hN : α.length = N) (hi : i ∈ α) (Af : LocalEnergy.Form State) :
    let A := operator q.e (Z s)
    let D := fderiv ℝ (operator q.e) (Z s) w
    let f := fullChange A D (g s)⁻¹ dl (a s) b (pulledBasePart q F α i x)
    let r := fullChange A D (g s)⁻¹ dl (a s) b (pulledStatePart q F α i x)
    let row := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    let f₀ := frozenFineTest (SmallFrozen.scaleCoeff ε c) row
    let r₀ := frozenRoughTest (SmallFrozen.scaleCoeff ε c) row
    let C := spatialBudget K
    0 ≤ C ∧
      let B := (1+ε)*C*pulledSize q F N m x
      m ^ (2*power α + 3/5) * Coupling.square Af f₀.1 f₀.2 ≤ 3 * ‖Af‖ * B^2 ∧
      m ^ (2*power α + 8/5) * (q.J (F x) * Coupling.square Af r₀.1 r₀.2) ≤
        3 * ‖Af‖ * (m * B^2) := by
  dsimp only
  have h0 : 0 ≤ (Z s).2.1.1 := hmatch.symm ▸ (hm.le.trans hmin)
  have h1 : (Z s).2.1.1 ≤ 1 := hmatch.symm ▸ hJ1
  obtain ⟨hC,hfg,hfr,hrg,hrr⟩ :=
    actual_uniform_spatial_tests q F x c Z g a α i hZ hr hg ha hJd h0 h1 hdJ hK hH hHK hA hD hU hV hl hdl hs hb hf hc hfin
  rw [hmatch] at hfr
  exact ⟨hC,spatial_pairing_keep_amplitude q F x c ε _ _ hε hm hmin hJ1 hN hi
    hC hfg hfr hrg hrr Af⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
