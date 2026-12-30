import MHDFourCusp.TiltedMaterialFrame

/-!
# A single spatial weight loss

For a lower order word there is space for a derivative in each of the
three spatial directions. Their weights cost at most m^(-9/10). This
also covers the factor 1/√J arising from a spatial derivative of J.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def spatialLoss (m : ℝ) : ℝ := m ^ (-(9:ℝ)/10)

def weightedNorm (J w : ℝ) (z : State) : ℝ := w * (Real.sqrt J * ‖z‖)

def transverseLoad (G : Graph) (W : Point → Col) (p : Point) (s w : ℝ) (i : Axis) : ℝ :=
  |s| * weightedNorm (G.fields.J p) w (transverseError G W p i)

theorem spatialLoss_one {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) : 1 ≤ spatialLoss m :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm hm₁ (by norm_num)

theorem spatialLoss_sqrt {m J : ℝ} (hm : 0 < m) (hj : m ≤ J) (hJ : J ≤ 1) :
    Real.sqrt J ≤ spatialLoss m * J := by
  have h : 1 ≤ spatialLoss m * Real.sqrt J := by
    have hμ := zero_le_one.trans (spatialLoss_one hm (hj.trans hJ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj) hμ)
    rw [spatialLoss, Real.sqrt_eq_rpow, ← Real.rpow_add hm]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm (hj.trans hJ) (by norm_num)
  simpa only [one_mul, mul_assoc, Real.mul_self_sqrt (hm.le.trans hj)] using
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg J)

theorem weightedNorm_nonneg {J w : ℝ} (hw : 0 ≤ w) (z : State) :
    0 ≤ weightedNorm J w z :=
  mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem weightedNorm_bound {J w S s K : ℝ} {z : State} (hw : 0 ≤ w)
    (hK : 0 ≤ K) (hs : w * (Real.sqrt J * s) ≤ S) (hz : ‖z‖ ≤ K * s) :
    weightedNorm J w z ≤ K * S := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hK)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
    (Real.sqrt_nonneg _)) hw).trans_eq (by ring)

theorem lengthJ_norm (G : Graph) (p : Point) (z : State) {A w : ℝ}
    (hj : 0 ≤ G.fields.J p) (hw : 0 ≤ w) (hA : ‖G.fields.A p‖ ≤ A) :
    w * lengthJ G p z ≤ Real.sqrt A * weightedNorm (G.fields.J p) w z := by
  have hA₀ := (norm_nonneg (G.fields.A p)).trans hA
  have hz : G.fields.A p z z ≤ A * ‖z‖^2 := by
    rw [sq, ← mul_assoc]
    have h := (G.fields.A p).le_opNorm₂ z z
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)))
  unfold lengthJ weightedNorm
  rw [Real.sqrt_mul hj]
  have h := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul hA₀, Real.sqrt_sq (norm_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (Real.sqrt_nonneg _)) hw).trans_eq (by ring)

theorem weighted_form {J w s K X Y : ℝ}
    {A : LocalEnergy.Form State} {v z : State}
    (hj : 0 ≤ J) (hw : 0 ≤ w) (hK : 0 ≤ K) (hs : |s| ≤ K * J)
    (hA : ‖A‖ ≤ X) (hv : weightedNorm J w v ≤ Y) :
    w^2 * |s * A v z| ≤ K * X * Y * weightedNorm J w z := by
  have hA₀ := (norm_nonneg A).trans hA
  have hKJ := (abs_nonneg _).trans hs
  have hp := A.le_opNorm₂ v z
  rw [Real.norm_eq_abs] at hp
  have hb := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs hb (abs_nonneg _) hKJ)
    (sq_nonneg _)).trans ?_
  calc
    _ = K * X * weightedNorm J w v * weightedNorm J w z := by
      unfold weightedNorm
      linear_combination -w^2*K*X*‖v‖*‖z‖ * Real.sq_sqrt hj
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (mul_nonneg hK hA₀)) (weightedNorm_nonneg hw z)

theorem weighted_diagonal {J w s K X Y : ℝ}
    {A : LocalEnergy.Form State} {v : State}
    (hj : 0 ≤ J) (hw : 0 ≤ w) (hK : 0 ≤ K) (hs : |s| ≤ K * J)
    (hA : ‖A‖ ≤ X) (hv : weightedNorm J w v ≤ Y) :
    w^2 * |s * A v v| ≤ K * X * Y^2 := by
  refine (weighted_form hj hw hK hs hA hv).trans ?_
  rw [pow_two Y, ← mul_assoc (K * X) Y Y]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg hK ((norm_nonneg A).trans hA))
    ((weightedNorm_nonneg hw _).trans hv))

/-- The constants in the one-step work depend only on the state norm
of the old word, its spatial neighbor and the packed coefficient change. -/
def stepCost (A P : ℝ) :=
  ((Real.sqrt A * uCost P)^2 + (Real.sqrt A * zCost P)^2)/2 +
    (Real.sqrt A * uCost P) * (Real.sqrt A * (2 * tCost P))

theorem work_step {u v r z t U V T S μ : ℝ}
    (hr : 0 ≤ u*r) (hz : 0 ≤ v*z) (ht : 0 ≤ u*t)
    (hU : u*r ≤ U*S) (hV : v*z ≤ V*S) (hT : u*t ≤ T*S) (hμ : 1 ≤ μ) :
    μ * (((u*r)^2 + (v*z)^2) / 2) + u^2 * (r*t) ≤
      μ * (((U^2 + V^2)/2 + U*T) * S^2) := by
  have hsq := add_le_add (pow_le_pow_left₀ hr hU 2) (pow_le_pow_left₀ hz hV 2)
  have hcross := mul_le_mul hU hT ht (hr.trans hU)
  have hcross' := hcross.trans (le_mul_of_one_le_left
    (mul_nonneg (hr.trans hU) (ht.trans hT)) hμ)
  linarith only [mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hμ), hcross']

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
