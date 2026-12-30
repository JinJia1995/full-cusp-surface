import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedJointCore

/-!
# The normal coefficient estimate after changing derivative weights

The weak input in the coefficient estimate is identically zero. Its
auxiliary square root can therefore be eliminated entirely. Only the
strong input uses the derivative base. The comparison of the actual
time component retains the physical J at every step.
-/
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 5400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open LowerMaterial
open Higher (plainSize plain_word_recovery plain_geometry_and_state)
open PressureEnergy (Fields totalDiv)
open scoped ContDiff

theorem plain_coefficient_input : ∀
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L P : ℝ} {K : Set Q}
    (_hm : 0 < m) (_he : 0 < ε) (_he₁ : ε ≤ 1) (_heq : q.e = e.scaled ε)
    (_hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (_hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (_hα : α ∈ Hierarchy.lower N) (_ht : t dt = 1)
    (_hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (_hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (_hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (_hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (_hg : 0 < g x) (_h : SmallChange.Bounds q (affineClock t d₀ g x) ε P),
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let T := lowerTiltedMass G W p a
    let S := plainSize q F ε N m x
    let u := m^power α
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) → (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    u * ‖g x • (G.c p).T (W p) (G.change p .a)‖ ≤
      g x * (ε * coefficientCost P M L) * (u*Real.sqrt T + S) :=
  rechecked_proof entrance_coefficient_input replacing
    [pulledScaledSize,pulled_scaled_geometry_and_state,entrance_lower_word_recovery]
    with [plainSize,plain_geometry_and_state,plain_word_recovery]

variable {k : Cut} {x : Point} {m ε M L c P A B K C w : ℝ}

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem plain_mass (w : ℝ) :
    0 ≤ k.unweightedMass w x ∧
    lowerWordMass k.q k.t k.d₀ k.g k.cut k.ν x k.N w ≤
      metricCost M L * k.unweightedMass w x ∧
    k.squareSum w (fun α => k.lowFlux α .t x) = k.q.J (k.F x) * k.unweightedMass w x := by
  obtain ⟨_,_,he,hTest,hU⟩ := h.test
  let d := h.transport
  exact LowerMaterial.entrance_mass_sum k.q k.t k.d₀ k.g k.cut k.ν x k.N w d.positive
    he hTest hU (d.weight.le.trans d.spacing) d.upper d.frame.state h.point.multiplier
    h.speed d.drift d.slope

theorem coefficient_work (hw : w ∈ Set.Ioc 0 1) :
    k.squareSum w (fun α =>
      |fullRow k.G (k.W α) (k.F x) (k.a x) (k.g x) -
        rowRemainder k.G (k.W α) (k.F x) (k.a x) (k.g x)|) ≤
      k.normalGain w x/2 + k.spacingGain w x/2 +
        (c*k.g x*ε/2)*(plainSize k.q k.F ε k.N w x)^2 := by
  let d := h.transport
  let f := k.G.fields
  let p := k.F x
  let a := k.a x
  let I := Hierarchy.lower k.N
  let u := fun α => w ^ power α
  let T := fun α => lowerTiltedMass k.G (k.W α) p a
  let Z := fun α => k.G.Z (k.W α) p
  let Y := fun α => lowerWork k.G (k.W α) p a
  let δ := k.G.change p .a
  let v := fun α => k.g x • (k.G.c p).T (k.W α p) δ
  let C₀ := coefficientCost P M L
  let S := plainSize k.q k.F ε k.N w x
  have hC : 0 ≤ C₀ := by
    have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
    unfold C₀ coefficientCost lowerWordCost
    positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨_,_,he,hTest,hU⟩ := h.test
  obtain ⟨_,_,_,_,_,_,hp,hν,hcut,hx⟩ := h.parameters
  obtain ⟨z,hz,hMz⟩ := h.kernel
  have hinput (α : Word) (hα : α ∈ I) :
      u α * ‖v α‖ ≤ k.g x*C₀*(u α*Real.sqrt (T α)+S) := by
    apply (plain_coefficient_input k.q k.t k.d₀ k.g k.cut k.ν x α k.N w hw.1 d.positive
      d.small he hTest hU hα d.tm d.upper d.valid d.inv d.smooth.self_of_nhds h.positive
      d.coeff h.speed d.slope d.drift h.point.multiplier).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hC d.small) h.positive.le)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.sqrt_nonneg _)) hS)
  have hE := Fields.endpoint_input_sum I power T v (fun _ => 0)
    (H := lowerWordMass k.q k.t k.d₀ k.g k.cut k.ν x k.N w)
    hw.1 le_rfl hw.2 h.positive.le hC (le_refl (0:ℝ)) hS le_rfl hinput (by intros; simp)
  have hR : 1 ≤ metricCost M L := by
    have hM : 0 ≤ M := zero_le_one.trans hTest.major
    unfold metricCost
    linarith only [mul_nonneg (sq_nonneg L) hM]
  have hB : 0 ≤ Fields.endpointCost I C₀ 0 := by unfold Fields.endpointCost; positivity
  have hit := hp.coefficient_plan.image_core d.positive d.small f p a hν hcut hx
    d.frame.state h.axes h.tilt hz hMz h.speed d.slope d.metric hB hR I u Z
      (fun α => v α + 0) (fun _ _ => Real.rpow_nonneg hw.1.le _) h.positive h.falls
      (h.plain_mass w).1 (h.plain_mass w).2.1 hE
  rw [normalGain,spacingGain,← div_mul_eq_mul_div,← div_mul_eq_mul_div (k.compression x)]
  refine le_trans (le_of_eq ?_) hit
  unfold Fields.lowerImageWork
  apply Finset.sum_congr rfl
  intro α _
  dsimp only
  rw [row_difference k.G (k.W α) p a (k.g x)]
  have sum : k.g x • lowerNonJCoeffState (k.G.c p) (k.W α p) δ +
      k.g x • lowerNonJCoeffGeom (k.G.c p) (k.W α p) δ = f.M p (v α + 0) := by
    rw [← smul_add, ← lower_nonJ_coeff_split, add_zero]
    unfold v
    rw [map_smul]
    rfl
  rw [← map_add,sum]
  rfl

end Core
#print axioms plain_coefficient_input
#print axioms Core.coefficient_work
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
