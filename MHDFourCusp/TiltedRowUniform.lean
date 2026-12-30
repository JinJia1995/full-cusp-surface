import MHDFourCusp.TiltedRowResidual

/-!
# Choosing the normalized constants

The operator estimates are uniform on a compact set of normalized
states, a lapse interval bounded away from zero and a fixed slope
ball. The first derivative of the normalized parameter uses the
first low-order jet and derivatives of the prescribed clock only.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open PressureRows (Axis Eigen HasD)
open Recovery.Product
open scoped ContDiff

def rowMaskCost := ∑ ν, ‖clockMaskCLM ν‖

theorem row_mask_bound (ν : ClockBranch) : ‖clockMaskCLM ν‖ ≤ rowMaskCost :=
  Finset.single_le_sum (f := fun κ => ‖clockMaskCLM κ‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ ν)

theorem row_uniform_constants (e : Eigen) (N : ℕ) (U G : ℝ) {K : Set Q}
    (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) (hU : 0 ≤ U) :
    ∃ CF CO K₀ K₁ K₂ : ℝ, RowComposition e N K U CF CO ∧
      0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (p : InterceptParam), p.1 ∈ K → 1/2 ≤ p.2.1 → p.2.1 ≤ G →
        (∑ i, |p.2.2 i|) ≤ 1/4 →
        ‖unitTilted e p‖ ≤ K₀ ∧ ‖fderiv ℝ (unitTilted e) p‖ ≤ K₁ ∧
          ‖fderiv ℝ (tiltedCoeff e) p‖ ≤ K₂ := by
  obtain ⟨CF,CO,hop⟩ := row_composition e N hc hr hU
  let L : Set InterceptParam :=
    K ×ˢ (Icc (1/2:ℝ) G ×ˢ Metric.closedBall (0 : Axis → ℝ) (1/4:ℝ))
  have hL : IsCompact L := hc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hg (p : InterceptParam) (hp : p ∈ L) : p.2.1 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.2.1.1).ne'
  have hu (p : InterceptParam) (hp : p ∈ L) : ContDiffAt ℝ ∞ (unitTilted e) p :=
    unitTilted_smooth e p (hr _ hp.1) (hg p hp)
  have ht (p : InterceptParam) (hp : p ∈ L) : ContDiffAt ℝ ∞ (tiltedCoeff e) p :=
    tiltedCoeff_smooth e p (hr _ hp.1) (hg p hp)
  obtain ⟨K₀,h₀,hv⟩ := compact_value hL hu
  obtain ⟨K₁,h₁,hd⟩ := compact_value (f := fderiv ℝ (unitTilted e)) hL
    (fun p hp => (hu p hp).fderiv_right (m := ∞) (by simp))
  obtain ⟨K₂,h₂,hf⟩ := compact_value (f := fderiv ℝ (tiltedCoeff e)) hL
    (fun p hp => (ht p hp).fderiv_right (m := ∞) (by simp))
  refine ⟨CF,CO,K₀,K₁,K₂,hop,h₀,h₁,h₂,?_⟩
  intro p hp hmin hmax ha
  have hball : p.2.2 ∈ Metric.closedBall (0 : Axis → ℝ) (1/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr ?_
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j => |p.2.2 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ha
  have h : p ∈ L := ⟨hp,⟨hmin,hmax⟩,hball⟩
  exact ⟨hv p h,hd p h,hf p h⟩

theorem row_parameter_step (z : Point → Q) (g : Point → ℝ) (a : Point → Axis → ℝ)
    (x : Point) (i : Index) {m U B : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hz : DifferentiableAt ℝ z x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x)
    (hlow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → m ^ low β * ‖jet β z x‖ ≤ U)
    (hclock : ‖step i g x‖ ≤ B) (hslope : ‖step i a x‖ ≤ B) :
    ‖step i (fun y => (z y,g y,a y)) x‖ ≤ max U B := by
  have he : low [i] = 0 := by
    rw [low,max_eq_left]
    have h := degree_hi [i]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one] at h
    linarith
  have hv : ‖step i z x‖ ≤ U := by
    have h := hlow [i] hN (by simp only [List.length_cons,List.length_nil]; omega)
    rw [he,Real.rpow_zero,one_mul] at h
    exact h
  have h : step i (fun y => (z y,g y,a y)) x = (step i z x,step i g x,step i a x) :=
    ((HasD.eval hz (Cartesian.e i)).prod
      ((HasD.eval hg (Cartesian.e i)).prod (HasD.eval ha (Cartesian.e i)))).value
  rw [h,Prod.norm_def,Prod.norm_def (step i g x,step i a x)]
  exact max_le_max hv (max_le hclock hslope)

/-- The positive clock words may satisfy a stronger O(ε) estimate.
The empty word costs at most two under the physical lapse and tilt bounds. -/
theorem row_clock_all (g : Point → ℝ) (a : Point → Axis → ℝ)
    (x : Point) (N : ℕ) {ε C : ℝ} (he : ε ≤ 1) (hC : 0 ≤ C)
    (hg : 1/2 ≤ g x) (ha : ∑ i, |a x i| ≤ 1/4)
    (h : ∀ (ν : ClockBranch) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ ε*C) :
    ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ max 2 C := by
  intro ν β hβ
  by_cases hpos : 0 < β.length
  · exact (h ν β hpos hβ).trans ((mul_le_of_le_one_left hC he).trans (le_max_right _ _))
  have hzero := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hpos)
  subst β
  have hgi : |(g x)⁻¹| ≤ 2 := by
    have h₀ : 0 < g x := by linarith only [hg]
    rw [abs_of_pos (inv_pos.mpr h₀),inv_le_iff_one_le_mul₀ h₀]
    linarith only [hg]
  have hval : |clockWeight (g x) (a x) ν| ≤ 2 := by
    rcases ν with (_|(_|i))
    · norm_num [clockWeight]
    · exact hgi
    have hi := (Finset.single_le_sum (f := fun j => |a x j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ha
    simp only [clockWeight,abs_neg,abs_mul]
    exact (mul_le_mul hgi hi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  let E := Grad Q →L[ℝ] Rows
  change ‖clockWeight (g x) (a x) ν • ContinuousLinearMap.id ℝ E‖ ≤ _
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (by rw [Real.norm_eq_abs]; exact hval.trans (le_max_left _ _))

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_uniform_constants
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_parameter_step
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_clock_all
