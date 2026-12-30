import MHDFourCusp.TiltedGeometryPaidRowUnits
import MHDFourCusp.EntranceInteriorRoughGeometry

/-! The source map is evaluated on the fixed compact set of normalized
states. In particular the factor used to restore the physical label
row cancels against the polarization amplitude. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open scoped ContDiff

theorem geometry_map_smooth (e : Eigen) (z : Q) (hr : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (fun y => geoSourceMap ((symbols e).coeff y)) z := by
  apply operator_smooth
  let p : Q × Rows := (z,0)
  have hz : ContDiffAt ℝ ∞ (@Prod.fst Q Rows) p := contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (@Prod.snd Q Rows) p := contDiffAt_snd
  have h := hr.smooth
  have hJ := h.J.comp p hz
  have hR := h.R.comp p hz
  have hV := h.V.comp p hz
  have hM := h.M.comp p hz
  have hRi (i : Fin 2) := (h.Ri i).comp p hz
  have hK (i : Fin 2) := contDiffAt_pi.mp hw.snd.fst.snd.snd i
  have hW (i : Fin 2) := contDiffAt_pi.mp hw.snd.snd.snd.fst i
  have hC (i : Fin 2) := contDiffAt_pi.mp hw.snd.fst.snd.fst i
  simp only [geoSourceMap_apply,StripNorm.geoSourceA,StripNorm.geoSourceI,extract]
  refine (((hJ.smul hw.snd.fst.fst).sub (hw.fst.smul hR)).add (hJ.smul ?_)).prodMk
    (contDiffAt_pi.mpr fun i => ((hJ.smul (hW i)).sub
      ((hK i).smul (hR.add (hJ.smul hV)))).add (hM.clm_apply (hC i)))
  exact ContDiffAt.sum fun i _ => (hK i).smul (hRi i)

theorem geometry_map_compact (e : Eigen) (K : Set Q) (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ‖geoSourceMap ((symbols e).coeff z)‖ ≤ D := by
  have hc : ContinuousOn (fun y => geoSourceMap ((symbols e).coeff y)) K :=
    fun z hz => (geometry_map_smooth e z (hr _ hz)).continuousAt.continuousWithinAt
  obtain ⟨D,hd⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max 0 D,le_max_left _ _,fun z hz => (hd z hz).trans (le_max_right _ _)⟩

theorem geometry_map_restore (c : SmallFrozen.Coeff) (ε : ℝ) (he : ε ≠ 0) (r : Rows) :
    geoSourceMap (SmallFrozen.scaleCoeff ε c) r = geoSourceMap c (scaleRows 1 ε r) := by
  have h := geoSourceMap_scale c ε 1 ε⁻¹ (inv_mul_cancel₀ he) (scaleRows 1 ε r)
  rw [scaleRows_recover ε he,one_smul] at h
  exact h

theorem geometry_pair_price {m J r X Y S C D : ℝ}
    (hm : 0 < m) (hmin : m ≤ J)
    (hY : 0 ≤ Y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hx : m ^ r * X ≤ C*S)
    (hy : m ^ (r + 3/10) * (Real.sqrt J * Y) ≤ D*S) :
    m ^ (2*r) * (X*Y) ≤ m ^ (-(4:ℝ)/5) * (C*D) * S^2 := by
  have h₁ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) hY)
    (Real.rpow_nonneg hm.le (r + 3/10))).trans hy
  have h₂ := mul_le_mul hx h₁ (mul_nonneg (Real.rpow_nonneg hm.le _)
    (mul_nonneg (Real.sqrt_nonneg _) hY)) (mul_nonneg hC hS)
  have hw : m ^ (-(4:ℝ)/5) * m ^ r * m ^ (r + 3/10) * Real.sqrt m = m ^ (2*r) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm,← Real.rpow_add hm,← Real.rpow_add hm]
    congr 1
    ring
  calc
    _ = m ^ (-(4:ℝ)/5) * ((m ^ r * X) * (m ^ (r + 3/10) * (Real.sqrt m * Y))) := by
      rw [← hw]
      ring
    _ ≤ m ^ (-(4:ℝ)/5) * ((C*S)*(D*S)) := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hm.le _)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
