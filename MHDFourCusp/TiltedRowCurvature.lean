import MHDFourCusp.TiltedMetricSquares
import MHDFourCusp.TiltedRowProducts
import MHDFourCusp.TiltedSpacingHessian

/-!
# The spatial square-root bound on the actual tilted slice

Use only a segment of radius ρ√J in each spatial direction. After
rescaling the segment and dividing its value by J, the second
derivative is bounded by ρ²U. The radius may shrink to zero with
the spacing while ρ stays fixed.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open Recovery.Product
open scoped ContDiff

def spacingDerivativeCost (ρ U : ℝ) : ℝ := (1 + ρ^2*U/2)/ρ

def spacingSegment (x : Point) (i : Index) (J ρ : ℝ) (s : ℝ) : Point :=
  x + (ρ * Real.sqrt J * s) • Cartesian.e i

theorem segment_derivative (F : Point → ℝ) (x : Point) (i : Index)
    (J ρ s : ℝ) (hF : DifferentiableAt ℝ F (spacingSegment x i J ρ s)) :
    HasDerivAt (fun t => F (spacingSegment x i J ρ t))
      (ρ * Real.sqrt J * step i F (spacingSegment x i J ρ s)) s := by
  let w := ρ * Real.sqrt J
  have h : HasDerivAt (spacingSegment x i J ρ) (w • Cartesian.e i) s := by
    simpa only [spacingSegment,w,mul_one] using
      (((hasDerivAt_id' s).const_mul w).smul_const (Cartesian.e i)).const_add x
  have hh := hF.hasFDerivAt.comp_hasDerivAt s h
  rw [map_smul,smul_eq_mul] at hh
  exact hh

theorem segment_spacing_derivative (J : Point → ℝ) (x : Point) (i : Index)
    {ρ U : ℝ} (hl : 0 < ρ) (hU : 0 ≤ U) (hp : 0 < J x)
    (h : ∀ s ∈ Icc (-1:ℝ) 1, let y := spacingSegment x i (J x) ρ s
      0 ≤ J y ∧ ContDiffAt ℝ ∞ J y ∧ step i (step i J) y ≤ U) :
    |step i J x| ≤ spacingDerivativeCost ρ U * Real.sqrt (J x) := by
  let X := spacingSegment x i (J x) ρ
  let w := ρ * Real.sqrt (J x)
  let f := fun s => J (X s) / J x
  let v := fun s => (w * step i J (X s)) / J x
  let a := fun s => (w * (w * step i (step i J) (X s))) / J x
  have h0 : X 0 = x := by simp [X,spacingSegment]
  have hf₀ : f 0 = 1 := by unfold f; rw [h0,div_self hp.ne']
  have hf (s) (hs : s ∈ Icc (-1:ℝ) 1) : HasDerivAt f (v s) s :=
    (segment_derivative J x i (J x) ρ s
      ((h s hs).2.1.differentiableAt (by simp))).div_const _
  have hv (s) (hs : s ∈ Icc (-1:ℝ) 1) : HasDerivAt v (a s) s :=
    ((segment_derivative (step i J) x i (J x) ρ s
      ((step_smooth (h s hs).2.1 i).differentiableAt (by simp))).const_mul w).div_const _
  have hw : w^2 = ρ^2 * J x := by unfold w; rw [mul_pow,Real.sq_sqrt hp.le]
  have ha (s) (hs : s ∈ Icc (-1:ℝ) 1) : a s ≤ ρ^2 * U := by
    unfold a
    rw [← mul_assoc,← sq,hw,mul_right_comm, mul_div_cancel_right₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left (h s hs).2.2 (sq_nonneg _)
  have hn (s) (hs : s ∈ Icc (-1:ℝ) 1) : 0 ≤ f s := div_nonneg (h s hs).1 hp.le
  have h₁ := sqrt_spacing_from_segment_curvature (by norm_num : (0:ℝ) < 1)
    (mul_nonneg (sq_nonneg ρ) hU) (by rw [hf₀]; norm_num : 0 < f 0) hf₀.le hf hv ha hn
  have hw₀ : 0 < w := mul_pos hl (Real.sqrt_pos.mpr hp)
  change |w * step i J (X 0) / J x| ≤ _ at h₁
  rw [h0,hf₀,Real.sqrt_one,mul_one,inv_one,max_self,abs_div,abs_of_pos hp,abs_mul,
    abs_of_pos hw₀,div_le_iff₀ hp] at h₁
  apply le_of_mul_le_mul_left _ hw₀
  refine h₁.trans_eq ?_
  unfold spacingDerivativeCost w
  have hh := Real.sq_sqrt hp.le
  calc
    _ = (1 + ρ^2*U/2) * (Real.sqrt (J x))^2 := by rw [hh]
    _ = _ := by field_simp; ring_nf; rw [hh]

theorem packed_spacing_derivative (Z : Point → Q) (x : Point) (i : Index)
    {ρ U : ℝ} (hl : 0 < ρ) (hU : 0 ≤ U) (hp : 0 < (Z x).2.1.1)
    (h : ∀ s ∈ Icc (-1:ℝ) 1, let y := spacingSegment x i (Z x).2.1.1 ρ s
      0 ≤ (Z y).2.1.1 ∧ ContDiffAt ℝ ∞ Z y ∧ ‖jet [i,i] Z y‖ ≤ U) :
    |step i (fun y => (Z y).2.1.1) x| ≤
      spacingDerivativeCost ρ U * Real.sqrt (Z x).2.1.1 := by
  let π : Q →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp
      ((ContinuousLinearMap.fst ℝ (Normal.Geometry (Fin 2)) H).comp
        (ContinuousLinearMap.snd ℝ State (Normal.Geometry (Fin 2) × H)))
  apply segment_spacing_derivative (fun y => (Z y).2.1.1) x i hl hU hp
  intro s hs
  let y := spacingSegment x i (Z x).2.1.1 ρ s
  obtain ⟨hj,hz,hd⟩ := h s hs
  refine ⟨hj,hz.snd.fst.fst,?_⟩
  change jet [i,i] (fun y => π (Z y)) y ≤ U
  rw [jet_linear hz π]
  let v := jet [i,i] Z y
  have hh : ‖π v‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self (π v)).trans (hh.trans hd)

theorem low_order_two (Z : Point → Q) (x : Point) (i : Index)
    {N : ℕ} {m U : ℝ} (hN : 3 ≤ N)
    (hlow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β Z x‖ ≤ U) : ‖jet [i,i] Z x‖ ≤ U := by
  have he : low [i,i] = 0 := by
    rw [low,max_eq_left]
    have h := degree_hi [i,i]
    norm_num at h
    linarith
  have h := hlow [i,i] (by change 2 ≤ N; omega) (by change 2*2 ≤ N+1; omega)
  rwa [he,Real.rpow_zero,one_mul] at h

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.packed_spacing_derivative
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.low_order_two
