import MHDFourCusp.PeakCompression

/-!
# Two independent smooth cutoffs supported strictly inside the pressure bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

/-- The auxiliary velocities have a common compact support inside (-1,1). -/
structure Local (V : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  off : ∀ x, 9/10 < |x| → V x = 0

variable {U V : ℝ → ℝ}

theorem Local.compact (h : Local V) : HasCompactSupport V := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(9/10:ℝ)) (b := 9/10))
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun g => hx (h.off x g)))

theorem Local.plane (h : Local V) : PlaneProfile (data V) :=
  Prescribed.pair_plane Bump.smooth h.smooth Bump.compact h.compact

theorem Local.support (h : Local V) (x : ℝ) (hx : 1 < |x|) : data V x = 0 := by
  rw [data,Prescribed.pair,Bump.outside hx.le,h.off x (by linarith only [hx]),
    Prescribed.acoustic_zero]

theorem q_range : 3/4 < q ∧ q < 76/100 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 Bump.q_pos.le
    rw [Bump.q_fourth]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [Bump.q_fourth]; norm_num

def χ (c : ℝ) : ContDiffBump c := ⟨1/16,1/8,by norm_num,by norm_num⟩

def join (F G : ℝ → ℝ) (x : ℝ) := χ q x * F x + χ (-q) x * G x

theorem local_join (hf : ContDiff ℝ ∞ U) (hg : ContDiff ℝ ∞ V) : Local (join U V) := by
  refine ⟨((χ q).contDiff.mul hf).add ((χ (-q)).contDiff.mul hg),?_⟩
  intro x hx
  have e (a : ℝ) (ha : |a| ≤ 76/100) : χ a x = 0 := by
    apply (χ a).zero_of_le_dist
    change 1/8 ≤ dist x a
    rw [Real.dist_eq]
    linarith only [abs_sub_abs_le_abs_sub x a,ha,hx]
  simp only [join,e q ((abs_of_pos Bump.q_pos).trans_le q_range.2.le),
    e (-q) (by rw [abs_neg,abs_of_pos Bump.q_pos]; exact q_range.2.le),zero_mul,zero_add]

theorem join_right (F G : ℝ → ℝ) : join F G =ᶠ[𝓝 q] F := by
  filter_upwards [Metric.closedBall_mem_nhds q (χ q).rIn_pos] with x hx
  have b : dist x q ≤ 1/16 := hx
  have h : (χ (-q)).rOut ≤ dist x (-q) := by
    change 1/8 ≤ _
    rw [Real.dist_eq] at b ⊢
    linarith only [(abs_le.mp b).1,le_abs_self (x- -q),q_range.1]
  rw [join,(χ q).one_of_mem_closedBall hx,(χ (-q)).zero_of_le_dist h,
    one_mul,zero_mul,add_zero]

theorem join_left (F G : ℝ → ℝ) : join F G =ᶠ[𝓝 (-q)] G := by
  filter_upwards [Metric.closedBall_mem_nhds (-q) (χ (-q)).rIn_pos] with x hx
  have b : dist x (-q) ≤ 1/16 := hx
  have h : (χ q).rOut ≤ dist x q := by
    change 1/8 ≤ _
    rw [Real.dist_eq] at b ⊢
    linarith only [(abs_le.mp b).2,neg_le_abs (x-q),q_range.1]
  rw [join,(χ (-q)).one_of_mem_closedBall hx,(χ q).zero_of_le_dist h,
    one_mul,zero_mul,zero_add]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Local.compact
#print axioms MHDFourCusp.MHD.General.OnePeak.Local.plane
#print axioms MHDFourCusp.MHD.General.OnePeak.Local.support
#print axioms MHDFourCusp.MHD.General.OnePeak.q_range
#print axioms MHDFourCusp.MHD.General.OnePeak.local_join
#print axioms MHDFourCusp.MHD.General.OnePeak.join_right
#print axioms MHDFourCusp.MHD.General.OnePeak.join_left
