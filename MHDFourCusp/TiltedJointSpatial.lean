import MHDFourCusp.TiltedLowerSourceMetric

/-!
# The spatial part of the corrected normal work

Put K = I − ∑ aᵢ Dᵢ. The term with a neighbouring spatial derivative
contains J times the inverse form A(V, K⁻¹ X). Split J between V and X.
Only X takes the spatial weight step. The argument does not spend any
part of the normal square or require a bound on K⁻¹ in a fixed norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

theorem clock_inverse_upper (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (z : State) :
    f.A p z (Ring.inverse (f.lowerClockMatrix p a) z) ≤ 2 * f.A p z z := by
  let y := Ring.inverse (f.lowerClockMatrix p a) z
  have hy := f.lowerClockMatrix_coercive p a hu hs ha y
  have he : f.lowerClockMatrix p a y = z :=
    (f.lowerClockMatrix_ringInverse p a hu hs ha z).2
  rw [he] at hy
  have hp : 0 ≤ f.A p ((2:ℝ) • z - y) ((2:ℝ) • z - y) :=
    ConeSpeed.metric_nonneg hu _
  have hc : f.A p y z = f.A p z y := metric_comm _ _ _
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hc] at hp
  change f.A p z y ≤ _
  linarith only [hp,hy,show 0 ≤ f.A p z z from ConeSpeed.metric_nonneg hu _]

end MHDFourCusp.MHD.PressureEnergy.Fields

namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp
open PressureEnergy (Graph Col Fields)
open PressureRows (D Axis dy db)

private theorem spatial_metric {A J w E : ℝ}
    (B : LocalEnergy.Form State) (z : State)
    (hA : ‖B‖ ≤ A) (hJ : 0 ≤ J) (hw : 0 ≤ w) (hE : E ≤ 2 * B z z) :
    w * Real.sqrt (J * E) ≤ Real.sqrt (2*A) * (w * (Real.sqrt J * ‖z‖)) := by
  have hA₀ : 0 ≤ A := (norm_nonneg B).trans hA
  have hB : B z z ≤ A * ‖z‖^2 := by
    have h := B.le_opNorm₂ z z
    rw [Real.norm_eq_abs] at h
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)))
  have h := Real.sqrt_le_sqrt
    (show E ≤ 2*A*‖z‖^2 by linarith only [hE,hB])
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*A),Real.sqrt_sq (norm_nonneg _)] at h
  rw [Real.sqrt_mul hJ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (Real.sqrt_nonneg _)) hw).trans_eq (by ring)

/-- D bounds |g μ|, A bounds the metric, P bounds the normal matrix
and the scalar speed. B controls Z and C its three spatial derivatives
in the physical square-root spacing norm. -/
def crossCost (D A P B C : ℝ) :=
  2*D * (Real.sqrt (2*A) * (P*B)) *
    ((7/3 : ℝ) * (2 * (Real.sqrt (2*A)*C)) + (7/12 : ℝ)*P*(Real.sqrt (2*A)*C))

def spatialCross (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let a := lowerClockSlope t g x
  let Z := G.Z W
  let L := Ring.inverse (f.lowerClockMatrix p a)
  let V := f.M p (Z p)
  let Y := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
  g x * (2 * f.m p * f.J p * f.A p V
    (L (Y + f.σ p • f.lowerSideMatrix p a (D db (Z ∘ F) x))))

theorem spatial_cross_paid (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    {m S w D₀ A P B C : ℝ} (hw : 0 ≤ w) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let a := lowerClockSlope t g x
    let Z := G.Z W
    let J := f.J p
    let T := m ^ (-(9:ℝ)/10)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) → 0 ≤ J →
    |g x * f.m p| ≤ D₀ → ‖f.A p‖ ≤ A → ‖f.M p‖ ≤ P → |f.σ p| ≤ P →
    w * (Real.sqrt J * ‖Z p‖) ≤ B*S →
    (∀ i : Axis, w * (Real.sqrt J * ‖D (dy i) (Z ∘ F) x‖) ≤ T * (C*S)) →
    w * (Real.sqrt J * ‖D db (Z ∘ F) x‖) ≤ T * (C*S) →
    w^2 * |spatialCross G W t d₀ g x| ≤ crossCost D₀ A P B C * T * S^2 := by
  intro F p f a Z J T hu hs ha hJ hD hA hM hσ hZ hX hU
  let L := Ring.inverse (f.lowerClockMatrix p a)
  let V := f.M p (Z p)
  let X := fun i => D (dy i) (Z ∘ F) x
  let U := D db (Z ∘ F) x
  let r := Real.sqrt (J * f.A p V (L V))
  let s := fun v => Real.sqrt (J * f.A p v v)
  let R := Real.sqrt (2*A)
  let H := R * (T * (C*S))
  have hP : 0 ≤ P := (norm_nonneg (f.M p)).trans hM
  have hV : w * (Real.sqrt J * ‖V‖) ≤ P*(B*S) := by
    have h := ((f.M p).le_opNorm (Z p)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) hw).trans
      ((show w * (Real.sqrt J * (P*‖Z p‖)) = P * (w*(Real.sqrt J * ‖Z p‖)) by ring).le.trans
        (mul_le_mul_of_nonneg_left hZ hP))
  have hr : w*r ≤ R * (P*(B*S)) :=
    (spatial_metric (f.A p) V hA hJ hw (f.clock_inverse_upper p a hu hs ha V)).trans
      (mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _))
  have hq (z : State) (hz : w * (Real.sqrt J * ‖z‖) ≤ T * (C*S)) :
      w*s z ≤ H := by
    have hn : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
    exact (spatial_metric (f.A p) z hA hJ hw
      (show f.A p z z ≤ 2 * f.A p z z by linarith only [hn])).trans
      (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
  have hx : w * (∑ i : Axis, s (X i)) ≤ 2*H := by
    rw [Fin.sum_univ_two,mul_add,two_mul]
    exact add_le_add (hq _ (hX 0)) (hq _ (hX 1))
  have hy : |f.σ p| * (w*s U) ≤ P*H :=
    mul_le_mul hσ (hq _ hU) (mul_nonneg hw (Real.sqrt_nonneg _)) hP
  have hz : (7/3 : ℝ) * (w * ∑ i : Axis, s (X i)) + (7/12 : ℝ) * (|f.σ p| * (w*s U)) ≤
      (7/3 : ℝ) * (2*H) + (7/12 : ℝ) * (P*H) :=
    add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) (mul_le_mul_of_nonneg_left hy (by norm_num))
  have hleft := mul_le_mul (mul_le_mul_of_nonneg_left hD (show (0:ℝ) ≤ 2 by norm_num))
    hr (mul_nonneg hw (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hD))
  have hl₀ := (show 0 ≤ 2 * |g x * f.m p| * (w*r) from
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg hw (Real.sqrt_nonneg _))).trans hleft
  have hQ (z : State) : 0 ≤ s z := Real.sqrt_nonneg _
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => hQ (X i)
  have hZ₀ : 0 ≤ (7/3 : ℝ) * (w * ∑ i : Axis, s (X i)) +
      (7/12 : ℝ) * (|f.σ p| * (w*s U)) :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hw hsum))
      (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (mul_nonneg hw (hQ U))))
  have hb := lower_actual_spatial_source_product G W t d₀ g x hu hs ha hJ
  change |spatialCross G W t d₀ g x| ≤
    2 * |g x * f.m p| * r * ((7/3 : ℝ) * (∑ i, s (X i)) + (7/12 : ℝ) * |f.σ p| * s U) at hb
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg w)).trans ?_
  calc
    _ = 2 * |g x * f.m p| * (w*r) * ((7/3 : ℝ) * (w * ∑ i : Axis, s (X i)) +
        (7/12 : ℝ) * (|f.σ p| * (w*s U))) := by ring
    _ ≤ _ := (mul_le_mul hleft hz hZ₀ hl₀).trans_eq (by unfold crossCost H R; ring)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.spatial_cross_paid
