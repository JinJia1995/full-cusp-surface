import MHDFourCusp.TiltedMaterialNormal
import MHDFourCusp.TiltedLowerCorePlan

/-!
# Budget for the normal terms

The threshold depends on bounds for the unmultiplied chart, the clock
and the normalized metric. It is selected before ν₀ and Δ. Neither the
inverse of the normal matrix nor the inverse spacing is used.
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

def normalThreshold (L A P H R C : ℝ) :=
  512 * L^2 * (normalCost A P H R C)^2

theorem normal_young {κ ν ε g r Q T a b C L : ℝ}
    (hκ : 0 < κ) (hν : 0 < ν) (he : 0 < ε) (hg : 0 < g) (hr : κ*g*ε ≤ r)
    (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (ha : a^2 ≤ 2*L*Q) (hb : b^2 ≤ 16*L*T)
    (hcost : 512*L^2*C^2 ≤ κ*ν) :
    g * (C*a*b) ≤ (g * (ν / ε) / 8) * Q + (r / 8) * T := by
  let X := g * (ν/ε) * Q
  let Y := r * T
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ κ*g*ε).trans hr
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have h : 16 * (g * (C*a*b))^2 ≤ X * Y := by
    calc
      _ = (16 * g^2 * C^2) * (a^2 * b^2) := by ring
      _ ≤ (16 * g^2 * C^2) * ((2*L*Q) * (16*L*T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg a).trans ha))
          (by positivity)
      _ = (512*L^2*C^2)*(g^2 * Q * T) := by ring
      _ ≤ (κ*ν)*(g^2 * Q * T) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = X * ((κ*g*ε)*T) := by unfold X; field_simp; ring
      _ ≤ X * Y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hT) hX
  have hb₁ : 8 * (g * (C*a*b)) ≤ X + Y := by
    apply le_of_sq_le_sq _ (add_nonneg hX hY)
    linarith only [h, sq_nonneg (X-Y)]
  unfold X Y at hb₁
  linarith only [hb₁]

theorem normal_comparison (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) {L : ℝ} (hL : 0 ≤ L) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let k := Ring.inverse (f.lowerClockMatrix p a)
    let Z := G.Z W p
    let v := f.M p Z
    let Q := f.A p v (k v)
    let T := mass G W t d₀ g x
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) → (∑ i, |a i| ≤ 1/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ z, ‖z‖^2 ≤ L * f.A p z z) →
    0 ≤ Q ∧ 0 ≤ T ∧ ‖v‖^2 ≤ 2*L*Q ∧ ‖Z‖^2 ≤ 16*L*T := by
  intro p f a k Z v Q T hu hs hd ha hm hrev
  have h₀ : 0 ≤ f.A p v v := ConeSpeed.metric_nonneg hu v
  have h₁ : 0 ≤ f.A p Z Z := ConeSpeed.metric_nonneg hu Z
  have hk : (16/23 : ℝ) * f.A p v v ≤ Q :=
    f.lowerClockInverse_damping p a hu hs ha k
      (fun z => (f.lowerClockMatrix_ringInverse p a hu hs ha z).2) v
  have hY : 0 ≤ square (f.A ∘ affineClock t d₀ g) (U G W t d₀ g) x :=
    Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hu _
  have hT := mass_coercive G W t d₀ g x hu hm hs hd ha
  change (1/16 : ℝ) * f.A p Z Z + (9/16 : ℝ) * square (f.A ∘ affineClock t d₀ g) (U G W t d₀ g) x ≤ T at hT
  have hq : f.A p v v ≤ 2*Q := by linarith only [h₀,hk]
  have ht : f.A p Z Z ≤ 16*T := by linarith only [hY,hT]
  refine ⟨by linarith only [h₀,hq], by linarith only [h₁,ht], ?_, ?_⟩
  · exact (hrev v).trans ((mul_le_mul_of_nonneg_left hq hL).trans_eq (by ring))
  · exact (hrev Z).trans ((mul_le_mul_of_nonneg_left ht hL).trans_eq (by ring))

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.normal_paid (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (W : Point → Col) {e : Eigen} {U : Set Q} {M L R H C κ ν₀ r : ℝ}
    (heq : q.e = e.scaled ε) (hTest : StripNorm.UniformTest (symbols e) Top.form U M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ U)
    (hsep : LowerMatrix.Separation e U R) (hκ : 0 < κ) (hν : 0 < ν₀)
    (hg : 0 < g x) (hr : κ*g x*ε ≤ r) (hcost : normalThreshold L A P H R C ≤ κ*ν₀) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let k := Ring.inverse (f.lowerClockMatrix p a)
    let v := f.M p (G.Z W p)
    let Q := f.A p v (k v)
    let T := mass G W t d₀ g x
    MetricDerivative G p H → CorrectionBounds G t d₀ g x C →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    |f.m p| ≤ 1 → f.m' p = ν₀ / ε →
    |normalWork G W t d₀ g x| ≤ (g x * f.m' p * Q + r * T) / 8 := by
  intro G p f a k v Q T hH hC hs hm hm₁ hm'
  let u := LowerMatrix.normalized ε (state q p)
  have hL := zero_le_one.trans hTest.metric
  have hrev (z : State) : ‖z‖^2 ≤ L * f.A p z z := (hTest.form u hK z).reverse
  have hn := d.normal_bound W heq hsep hK (hTest.regular u hK) hH hC hm₁
  rw [abs_of_pos hg] at hn
  obtain ⟨hQ,hT,hv,hZ⟩ := normal_comparison G W t d₀ g x hL d.frame.state hs
    d.drift d.slope hm hrev
  have h := normal_young hκ hν d.positive hg hr hQ hT hv hZ hcost
  refine hn.trans (h.trans_eq ?_)
  rw [hm']
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
