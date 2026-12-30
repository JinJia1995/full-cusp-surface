import MHDFourCusp.TiltedJointFaces
import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedMovingSoftBulk

/-!
# A uniform transition cost for the two reduced currents
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff

private theorem reduced_face {b : Box} {r s W : ℝ} {I : Finset Word}
    {F : Word → PressureEnergy.Flux} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hf : ∀ α ∈ I, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      |F α .a (event s z)| ≤ W) :
    |face b I F r s| ≤ (I.card : ℝ) * (Hierarchy.cutVariation b * W) := by
  unfold face
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hr _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hr hr₁ (mul_nonneg (by norm_num) (power_nonneg α)))).trans
      (Hierarchy.collar_integral (hf α hα))

def lowerPrice (n : ℕ) (V M A P B H : ℝ) :=
  ((Hierarchy.lower (n+1)).card : ℝ) *
    (V * (|lowFacePrice A P B H| + |geomFacePrice M A P B H|))

theorem lowerPrice_nonneg (n : ℕ) (M A P B H : ℝ) {V : ℝ} (hv : 0 ≤ V) :
    0 ≤ lowerPrice n V M A P B H := by unfold lowerPrice; positivity

theorem lowerFaces_bound {b : Box} {k : Cut} {s m w ε M L c P A B K C H V : ℝ} {n : ℕ}
    (hs : s ∈ Icc b.start b.stop) (hw : w ∈ Ioc (0:ℝ) 1) (hn : n+1 ≤ k.N)
    (hp : ∀ z ∈ Icc b.lo b.hi, k.Core (event s z) m ε M L c P A B K C)
    (hv : Hierarchy.cutVariation b ≤ V) (hc : k.CollarJets b H) :
    k.lowerFaces b n w s ≤ lowerPrice n V M A P B H := by
  have jet (α : Word) (hα : α ∈ Hierarchy.lower (n+1))
      (z) (hz : z ∈ Icc b.lo b.hi) (cut : b.slope z ≠ 0) :
      ‖pulledStateJet k.q k.F α (event s z)‖ ≤ H :=
    (hc s hs z hz (Or.inr cut) α (List.length_pos_iff.mpr (Finset.mem_erase.mp hα).1)
      (Hierarchy.below (lower_mem hn hα)).le).1
  let I := Hierarchy.lower (n+1)
  have le (a : ℝ) : (I.card : ℝ) * (Hierarchy.cutVariation b * a) ≤
      (I.card : ℝ) * (V * |a|) :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self a)
      (Hierarchy.cutVariation_nonneg b)).trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))
      (Nat.cast_nonneg _)
  unfold lowerFaces lowerPrice
  rw [mul_add,mul_add]
  apply add_le_add
  · refine (le_abs_self _).trans ((reduced_face hw.1.le hw.2 ?_).trans (le _))
    exact fun α hα z hz cut => (hp z hz).low_face (jet α hα z hz cut)
  · refine (le_abs_self _).trans ((reduced_face hw.1.le hw.2 ?_).trans (le _))
    exact fun α hα z hz cut => (hp z hz).geom_face (jet α hα z hz cut)

theorem rate_one {a m r : ℝ} (ha : a ≤ 1) (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) :
    1 ≤ Higher.rate a r m := by
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hm.trans_le hr) hr₁ (by norm_num))
    (Real.one_le_rpow ((one_le_div hm).mpr hr) (by linarith only [ha]))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.lowerPrice_nonneg
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.lowerFaces_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.rate_one
