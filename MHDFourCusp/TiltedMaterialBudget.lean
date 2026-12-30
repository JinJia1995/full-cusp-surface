import MHDFourCusp.TiltedMaterialThreshold
import MHDFourCusp.TiltedMaterialQ0
import MHDFourCusp.TiltedJointSpatial

/-!
# The pointwise budget for the material background

Only the normal terms use the signed squares. The remaining derivative
of Z is kept in the original spatial cross term. All transverse errors
are collected with their actual physical weight and outer lapse.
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

def materialCost (A P B K H ν₀ : ℝ) :=
  transverseCost A P B K + spacingCost A P B +
  qWorkCost A P B + B * regularJCost A P H ν₀ * (zCost P)^2

def materialLoadCost (A P : ℝ) := 2 * loadCost A P + qLoadCost A P

theorem zBackground_split (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let z := G.Z W p
    zBackground G W t d₀ g x =
      spacingWork G W t d₀ g x + qWork G W p (lowerClockSlope t g x) (g x) +
      spatialCross G W t d₀ g x + g x * f.J p * regularJ f p z z +
      normalWork G W t d₀ g x := by
  intro p f z
  simp only [zBackground,spacingWork,qWork,qInput,spatialCross,regularJ,
    normalWork,correctionWork,Fields.regularForms,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,p,f,z]
  ring

private theorem collect_material {u X Z W D Y T J Q μ S E A B C F K L ε : ℝ}
    (hz : Z = D + Y + W + J + T)
    (hx : u^2 * |X - Z| ≤ μ * (A * S^2) + K * S * E)
    (hd : u^2 * |D| ≤ μ * (B * S^2))
    (hy : u^2 * |Y| ≤ C * ε * S^2 + L * S * E)
    (hj : u^2 * |J| ≤ F * S^2)
    (ht : |T| ≤ Q) (hε : ε ≤ 1) (hμ : 1 ≤ μ)
    (hC : 0 ≤ C) (hF : 0 ≤ F) :
    u^2 * |X - W| ≤ u^2 * Q + μ * ((A + B + C + F) * S^2) + (K + L) * S * E := by
  have hY : C * ε * S^2 ≤ μ * (C * S^2) := by
    rw [mul_right_comm C, mul_comm μ]
    exact mul_le_mul_of_nonneg_left (hε.trans hμ) (by positivity)
  have hJ := le_mul_of_one_le_left (mul_nonneg hF (sq_nonneg S)) hμ
  have h : |X - W| ≤ |X-Z| + |D| + |Y| + |J| + |T| := by
    have h₀ : X - W = X - Z + D + Y + J + T := by rw [hz]; ring
    rw [h₀]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg u),hx,hd,hy,hj,hY,hJ,
    mul_le_mul_of_nonneg_left ht (sq_nonneg u)]

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.background_paid (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : α ∈ Hierarchy.lower N)
    {e : Eigen} {U : Set Q} {M L R H C κ ν₀ r : ℝ}
    (heq : q.e = e.scaled ε) (hTest : StripNorm.UniformTest (symbols e) Top.form U M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ U)
    (hsep : LowerMatrix.Separation e U R) (hκ : 0 < κ) (hν : 0 < ν₀)
    (hg : 0 < g x) (hr : κ*g x*ε ≤ r) (hcost : normalThreshold L A P H R C ≤ κ*ν₀) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let a := lowerClockSlope t g x
    let k := Ring.inverse (f.lowerClockMatrix p a)
    let W := entranceWordColumn q t d₀ g α
    let v := f.M p (G.Z W p)
    let Q := f.A p v (k v)
    let T := mass G W t d₀ g x
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
    MetricDerivative G p H → CorrectionBounds G t d₀ g x C →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    |f.m p| ≤ 1 → f.m' p = ν₀ / ε → Graph.ColumnC1 W p →
    u^2 * |background G W t d₀ g x - spatialCross G W t d₀ g x| ≤
      u^2 * ((g x * f.m' p * Q + r * T) / 8) +
      spatialLoss m * (materialCost A P B K H ν₀ * S^2) +
      materialLoadCost A P * S * totalLoad G W p (g x) u := by
  intro G F p f a k W v Q T u S hH hC hs hm hm₁ hm' hw
  have h₀ : 0 < α.length := List.length_pos_of_ne_nil (Finset.mem_erase.mp hα).1
  have hN := Hierarchy.below hα
  have hJ : u^2 * |g x * f.J p * regularJ f p (G.Z W p) (G.Z W p)| ≤
      B * regularJCost A P H ν₀ * (zCost P)^2 * S^2 := by
    exact (d.regularJ_work α N h₀ hN.le hν.le hH hm₁ hm').trans_eq (by ring)
  have ht := d.normal_paid W heq hTest hK hsep hκ hν hg hr hcost hH hC hs hm hm₁ hm'
  have hP := zero_le_one.trans d.coeff.one
  have hB := d.bound.nonneg
  have hA : 0 ≤ A := (norm_nonneg (f.A p)).trans d.metric
  have hH₀ : 0 ≤ H := (norm_nonneg (partialD .a f.A p)).trans (hH .a)
  have hQ : 0 ≤ qWorkCost A P B := by
    unfold qWorkCost zCost qInputCost tCost yCost
    positivity
  have hF : 0 ≤ B * regularJCost A P H ν₀ * (zCost P)^2 := by
    unfold regularJCost formCost
    positivity
  exact collect_material (zBackground_split G W t d₀ g x) (d.background_bound α N h₀ hN hw)
    (d.spacing_bound α N h₀ hN.le hm₁) (d.qWork_bound α N h₀ hN.le hs hm) hJ ht
    d.small (spatialLoss_one d.weight (d.spacing.trans d.upper)) hQ hF

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
