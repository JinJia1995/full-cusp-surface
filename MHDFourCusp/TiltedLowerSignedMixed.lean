import MHDFourCusp.TiltedLowerNonJ
import MHDFourCusp.EntranceMixedPairAssembly

/-!
# The signed time singleton in the compensated lower current

In the lower current the test is the functional
`v ↦ 2 A ((K - ℓ M) Z) (K⁻¹ v)`. Its norm with the factor √J is
controlled by the actual lower time mass. Apply the time-to-side
gain to this functional before summing the mixed terms. The explicit
spacing hit keeps its sign. The other two time derivatives are
estimated separately at fixed input.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open Recovery.Product
open PressureEnergy (Graph Col)
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open scoped ContDiff

/-- This is the vector left after removing the principal clock matrix
from the first fine image. It includes both hits on the clock. -/
def lowerMixedVector (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) : State :=
  let F := affineClock t d₀ g
  let p := F x
  let z := state q ∘ F
  let d := q.data p
  let c₀ := c q p
  let a := lowerClockSlope t g
  let R := nativeRhs q ∘ F
  let β := α.erase none
  let H := projectedLower q.e d (unpackValue (jet α z x)) +
    nonlinear α (valueProjection q.e d.V) z x
  let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
    fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
      lowerClock (fun y => -a y i) β (step none R) x) - a x i • H
  (-clockρ c₀ (a x)) • clockT c₀ E + clockC c₀ (a x) (clockd c₀ E)

/-- The first factor U controls the weighted dual test. S controls
the source from the same cut. Keeping the three exponents distinct is
useful when taking the minimum-spacing integral. -/
def lowerMixedCost (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (N : ℕ) (m ε B C₁ C₂ C₃ Γg Γa U : ℝ) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let c₀ := c q p
  let a := lowerClockSlope t g x
  let S := pulledScaledSize q F ε N m x
  let B₀ := Products.cost N C₁ B * (ε⁻¹*S)
  let B₁ := (2:ℝ)^N * (Products.cost N C₂ B * (ε⁻¹*S))
  let P := fixedVMap (q.V p)
  let T := fun i => -(clockρ c₀ a • c₀.C i) + c₀.d i • clockC c₀ a
  ∑ i, ‖T i‖ * (m ^ (-(7/10 : ℝ)) * (U * ((|g x| * ‖P‖) * B₀)) +
      ‖P‖ * (m ^ (-(1/10 : ℝ)) * (U * ((2:ℝ)^N * ((Γg+Γa)*B₀)))) +
      |a i| * (m ^ (-(1/2 : ℝ)) * (U * (3*C₃*S)) +
        m ^ (-(1/10 : ℝ)) * (U * B₁)))

private theorem mixed_image_dual
    (c₀ : TimeCoeff) (a : Axis → ℝ) (E : Axis → State)
    (m p z : ℝ) (hm : 0 < m) (hz : 0 ≤ z) (B : Axis → ℝ)
    (hE : ∀ i, m ^ (2*p) * (z*‖E i‖) ≤ B i) :
    m ^ (2*p) * (z * ‖-(clockρ c₀ a • clockT c₀ E) + clockC c₀ a (clockd c₀ E)‖) ≤
      ∑ i, ‖-(clockρ c₀ a • c₀.C i) + c₀.d i • clockC c₀ a‖ * B i := by
  let T := fun i => -(clockρ c₀ a • c₀.C i) + c₀.d i • clockC c₀ a
  have hT :
      -(clockρ c₀ a • clockT c₀ E) + clockC c₀ a (clockd c₀ E) = ∑ i, T i (E i) := by
    simp only [T,clockT,clockd,Finset.smul_sum,map_sum,map_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [hT]
  have hw : 0 ≤ m ^ (2*p) := Real.rpow_nonneg hm.le _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz) hw).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ m ^ (2*p) * (z * (‖T i‖ * ‖E i‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((T i).le_opNorm _) hz) hw
    _ = ‖T i‖ * (m ^ (2*p) * (z*‖E i‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)

/-- The mixed vector in the actual entrance column can be paired with
any test whose weighted norm is bounded by U. No operator norm of the
inverse clock is needed. -/
theorem entrance_lower_mixed_pair
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (e : Eigen) (K : Set Q)
    (m ε B C₁ C₂ C₃ Γg Γa z U : ℝ)
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hC₃ : 0 ≤ C₃) (hΓg : 0 ≤ Γg) (hΓa : 0 ≤ Γa)
    (heq : q.e = e.scaled ε) (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (hS : let F := affineClock t d₀ g
      ContDiffAt ℝ ∞ (state q ∘ F) x ∧ state q (F x) ∈ K)
    (hJ : let p := affineClock t d₀ g x; m ≤ q.J p ∧ q.J p ≤ 1)
    (hB : Products.Sup N m B (state q ∘ affineClock t d₀ g) x)
    (hC₁ : Products.Derivatives K N C₁ (ValueRate.rhs (symbols q.e)))
    (hC₂ : Products.Derivatives K N C₂
      (fderiv ℝ (valueProjection q.e (q.V (affineClock t d₀ g x)))))
    (hR : DifferentiableAt ℝ e.vector (q.args (affineClock t d₀ g x)))
    (hC : let p := affineClock t d₀ g x
      let f := e.frame (unpackValue (LowerMatrix.normalized ε (state q p)))
      (∀ u, ‖projectedLowerState f u‖ ≤ C₃*‖u‖) ∧
      (∀ k, ‖f.σ • f.turn k‖ ≤ C₃*‖k‖) ∧ |f.σ| ≤ C₃)
    (hg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γg)
    (ha : ∀ i : Axis, ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) (fun y => -(t y * D (dy i) g y))) x‖ ≤ Γa)
    (hz : 0 ≤ z)
    (hZ : m ^ power α * (Real.sqrt (q.J (affineClock t d₀ g x)) * z) ≤ U) :
    m ^ (2*power α) * (z * ‖lowerMixedVector q t d₀ g x α‖) ≤
      lowerMixedCost q t d₀ g x N m ε B C₁ C₂ C₃ Γg Γa U := by
  let F := affineClock t d₀ g
  let p := F x
  let d := q.data p
  let a := lowerClockSlope t g x
  let S := pulledScaledSize q F ε N m x
  let B₀ := Products.cost N C₁ B * (ε⁻¹*S)
  let B₁ := (2:ℝ)^N * (Products.cost N C₂ B * (ε⁻¹*S))
  let V₀ := projectedLower q.e d (unpackValue (jet α (state q ∘ F) x)) +
    nonlinear α (valueProjection q.e d.V) (state q ∘ F) x
  let R := nativeRhs q ∘ F
  let β := α.erase none
  let L := fixedVMap d.V
  let E := fun i => g x • L (jet β (step (sideIndex i) R) x) +
    L (lowerClock g β (step (sideIndex i) R) x +
      lowerClock (fun y => -(t y * D (dy i) g y)) β (step none R) x) - a i • V₀
  let Ebound := fun i => m ^ (-(7/10 : ℝ)) * (U * ((|g x| * ‖L‖) * B₀)) +
      ‖L‖ * (m ^ (-(1/10 : ℝ)) * (U * ((2:ℝ)^N * ((Γg+Γa)*B₀)))) +
      |a i| * (m ^ (-(1/2 : ℝ)) * (U * (3*C₃*S)) +
        m ^ (-(1/10 : ℝ)) * (U * B₁))
  have hm₁ := hJ.1.trans hJ.2
  have hJ₀ := hm.le.trans hJ.1
  have hU : 0 ≤ U :=
    (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) hz)).trans hZ
  have hRhs (γ : Word) (hγ : 0 < γ.length) (hγN : γ.length ≤ N) :
      m ^ power γ * (Real.sqrt (q.J p) * ‖jet γ R x‖) ≤ B₀ :=
    entrance_weak_native_rhs q F x N m ε B C₁ K hm hm₁ he he₁ hJ₀ hJ.2
      hS.1 hS.2 hC₁ hB γ hγ hγN
  have hB₀ : 0 ≤ B₀ := by
    have hB' := zero_le_one.trans hB.one
    have hC' := hC₁.pos
    change 0 ≤ Products.cost N C₁ B * (ε⁻¹*S)
    unfold Products.cost S pulledScaledSize
    positivity
  have hlin := entrance_projected_lower_pair q F x e α N m ε C₃ z U hm he he₁
    heq hJ.1 hJ.2 (List.length_pos_of_mem hα) hN hC₃ hz hU hR hZ hC
  have hnon := entrance_projected_nonlinear_pair q F x N m ε B C₂ z U K hm hm₁ he he₁
    hJ.1 hJ.2 hS.1 hS.2 hC₂ hB α hp hN hz hU hZ
  have hbound (j : Axis) : m ^ (2*power α) * (z * ‖E j‖) ≤ Ebound j := by
    have hside := entrance_mixed_side_pair q t d₀ g x j α N m B₀ z U
      hm hm₁ hJ.1 hα hp hN hz hU hZ hRhs
    have hhits := entrance_mixed_clock_hits_pair q t d₀ g x j α N m Γg Γa B₀ z U
      hm hm₁ hJ.1 hα hp hN hΓg hΓa hB₀ hz hU hZ hg (ha j) hRhs
    exact mixed_component_pair m (power α) z (a j) _ _ _ _ _ _ _ L _ hm
      hz hside hhits hlin hnon
  change m ^ (2*power α) * (z * ‖-clockρ (c q p) a • clockT (c q p) E +
    clockC (c q p) a (clockd (c q p) E)‖) ≤ _
  rw [neg_smul]
  exact mixed_image_dual (c q p) a E m (power α) z hm hz Ebound hbound

/-- The lower test is measured in the same mass as the other lower
sources. The price of the dual test is exactly one square root of J. -/
theorem lower_mixed_dual_of_mass
    (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (E : State) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let r := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let z := ((8/3 : ℝ) * Real.sqrt ‖f.A p‖ * r) / Real.sqrt (f.J p)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 < f.J p →
    |2 * f.A p (N₀ (G.Z W p)) (L E)| ≤ z * ‖E‖ := by
  intro p f a L N₀ r z hu hs ha hd hmult hJ
  have h := lower_nonJ_test_from_time_mass G W t d₀ g x E hu hs ha hd hmult hJ
  unfold z
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos_of_pos hJ), mul_comm]
  exact h

/-- In the compensated lower Z term, the coefficient of the positive
time mass is at most one. This is independent of any norm comparison. -/
theorem lower_signed_principal_mass
    (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (rate : ℝ) (hrate : 0 ≤ rate) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let Z := G.Z W p
    f.U p ∈ Ω →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    0 < f.J p →
    2 * rate * f.A p (N₀ Z) Z ≤
      (2 * rate / f.J p) * affineLowerCurrent G W t d₀ g .t x := by
  intro p f a N₀ Z hu ha hd hJ
  have hY : 0 ≤ G.squareY W p := by
    unfold Graph.squareY
    exact Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _
  have hi (i : Axis) : -(7/4 : ℝ) * |a i| ≤ a i * G.d i p := by
    have h' : |a i * G.d i p| ≤ (7/4 : ℝ) * |a i| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)).trans_eq (mul_comm _ _)
    linarith only [(abs_le.mp h').1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at hsum
  have hYcoef : 0 ≤ 1 + ∑ i, a i * G.d i p := by linarith only [hsum,ha]
  have htime : f.A p (N₀ Z) Z ≤ lowerTiltedMass G W p a := by
    rw [lower_time_form_on_existing_mass]
    exact le_add_of_nonneg_right (mul_nonneg hYcoef hY)
  have hc : affineLowerCurrent G W t d₀ g .t x = f.J p * lowerTiltedMass G W p a :=
    affineLowerCurrent_time G W t d₀ g x
  rw [hc, ← mul_assoc, div_mul_cancel₀ _ hJ.ne']
  exact mul_le_mul_of_nonneg_left htime (by positivity)

/-- Combine a signed rate, one mixed vector and the two held-time
terms. The intercept loses one half power, the slope loses none. -/
theorem lower_nonJ_time_error_bound
    (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (Y E Es E₀ : State)
    (m r rate B Bs B₀ : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let Z := G.Z W p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let U := (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * (m ^ r * mass)
    let z := ((8/3 : ℝ) * Real.sqrt ‖f.A p‖ * mass) / Real.sqrt (f.J p)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    2 * f.A p (N₀ Z) (L Y) =
      2 * rate * f.A p (N₀ Z) Z +
        2 * f.A p (N₀ Z) (L (rate • E + (f.J p • Es + E₀))) →
    m ^ (2*r) * (z * ‖E‖) ≤ B →
    m ^ r * (Real.sqrt (f.J p) * ‖Es‖) ≤ Bs →
    m ^ r * ‖E₀‖ ≤ B₀ →
    m ^ (2*r) * |2 * f.A p (N₀ Z) (L Y) - 2 * rate * f.A p (N₀ Z) Z| ≤
      |rate| * B + U * (Bs + m ^ (-(1/2 : ℝ))*B₀) := by
  intro p f a L N₀ Z mass U z hu hs ha hd hmult hmJ he hE hEs hE₀
  let A := f.A p (N₀ Z)
  let v := f.J p • Es + E₀
  let w := m ^ (2*r)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hMix : |2*A (L E)| ≤ z*‖E‖ :=
    lower_mixed_dual_of_mass G W t d₀ g x E hu hs ha hd hmult (hm.trans_le hmJ)
  have hHeld := lower_nonJ_held_time_work G W t d₀ g x Es E₀ m r Bs B₀ hm
    hu hs ha hd hmult hmJ hEs hE₀
  rw [sq_weight hm.le r] at hHeld
  have heq : 2*A (L Y) - 2*rate*A Z = rate*(2*A (L E)) + 2*A (L v) := by
    have hh : 2*A (L Y) = 2*rate*A Z + 2*A (L (rate • E + v)) := he
    rw [hh, map_add, map_smul, map_add, map_smul, smul_eq_mul]
    ring
  change w * |2*A (L Y) - 2*rate*A Z| ≤ _
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
  rw [mul_add,abs_mul,mul_left_comm w |rate|]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hMix hw).trans hE) (abs_nonneg rate)) hHeld

/-- The first fine image of the time singleton, including the multiplicity
of the time letter and the single lapse of the pulled current. -/
def lowerTimeSingleton (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) : State :=
  let F := affineClock t d₀ g
  let w := pulledStateJet q F α x
  lowerNonJFineMap (c q (F x)) (g x • (-(α.count none : ℝ) •
    step none (entrancePressureOperator q t d₀ g) x (Pi.single none w)))

/-- The two losses on the held derivatives of the time rows. The constants
are derivative norms in the fixed unit, with the physical lapse restored. -/
def lowerHeldCost (e : Eigen) (θ : InterceptParam) (α : Word)
    (m G₀ K₀ Kₛ Bθ U S : ℝ) : ℝ :=
  let c₁ := (symbols e).coeff θ.1
  let C₀ := G₀ * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K₀ * Bθ
  let Cₛ := G₀ * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * Kₛ * Bθ
  U * (Cₛ*S + m ^ (-(1/2 : ℝ))*(C₀*S))

/-- Weighted signed work of the actual time singleton. The first estimate
keeps the sign for either sign of the clock derivative. In compression the
second estimate charges the exact principal coefficient to the current.
The transverse gain here requires an unclipped power of at least one. -/
theorem entrance_lower_nonJ_signed_mixed
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (e : Eigen) (K : Set Q)
    (m ε B C₁ C₂ C₃ Γg Γa G₀ K₀ Kₛ Bθ : ℝ)
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hC₃ : 0 ≤ C₃) (hΓg : 0 ≤ Γg) (hΓa : 0 ≤ Γa)
    (heq : q.e = e.scaled ε) (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (ht : t dt = 1) (hi : ∀ i : Axis, t (dy i) = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hS : let F := affineClock t d₀ g
      ContDiffAt ℝ ∞ (state q ∘ F) x ∧ state q (F x) ∈ K)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (affineClock t d₀ g) y)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x)))
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hJ : let p := affineClock t d₀ g x; m ≤ q.J p ∧ q.J p ≤ 1)
    (hB : Products.Sup N m B (state q ∘ affineClock t d₀ g) x)
    (hC₁ : Products.Derivatives K N C₁ (ValueRate.rhs (symbols q.e)))
    (hC₂ : Products.Derivatives K N C₂
      (fderiv ℝ (valueProjection q.e (q.V (affineClock t d₀ g x)))))
    (hdiff : DifferentiableAt ℝ e.vector (q.args (affineClock t d₀ g x)))
    (hC : let p := affineClock t d₀ g x
      let f := e.frame (unpackValue (LowerMatrix.normalized ε (state q p)))
      (∀ u, ‖projectedLowerState f u‖ ≤ C₃*‖u‖) ∧
      (∀ k, ‖f.σ • f.turn k‖ ≤ C₃*‖k‖) ∧ |f.σ| ≤ C₃)
    (hΓgjet : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γg)
    (hΓajet : ∀ i : Axis, ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) (fun y => -(t y * D (dy i) g y))) x‖ ≤ Γa)
    (hG : |g x| ≤ G₀) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := lowerClockSlope t g
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let Z := G.Z W p
    let L := Ring.inverse (f.lowerClockMatrix p (a x))
    let N₀ := f.lowerClockMatrix p (a x) - f.m p • f.M p
    let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
    let T := affineLowerCurrent G W t d₀ g .t x
    let U := (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * (m ^ power α * Real.sqrt ((17/9 : ℝ)*T))
    let S := pulledScaledSize q F ε N m x
    let err := |rate| * lowerMixedCost q t d₀ g x N m ε B C₁ C₂ C₃ Γg Γa U +
      lowerHeldCost e (θ x) α m G₀ K₀ Kₛ Bθ U S
    let work := 2 * f.A p (N₀ Z) (L (lowerTimeSingleton q t d₀ g x α))
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₀ →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ Kₛ →
    ‖step none θ x‖ ≤ Bθ →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ^ (2*power α) * |work - 2 * rate * f.A p (N₀ Z) Z| ≤ err ∧
      (0 ≤ rate → m ^ (2*power α) * work ≤
        m ^ (2*power α) * ((2 * rate / q.J p) * T) + err) := by
  intro F p z a θ G f W Z L N₀ rate T U S err work hK₀ hKₛ hBθ hs htilt hd hmult
  let w := pulledStateJet q F α x
  let rs := step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x
  let r₀ := step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
  let out := lowerNonJFineMap (c q p)
  let es := out (g x • (-(α.count none : ℝ) • rs))
  let e₀ := out (g x • (-(α.count none : ℝ) • r₀))
  let E := lowerMixedVector q t d₀ g x α
  let mass := Real.sqrt ((17/9 : ℝ)*T)
  let ztest := ((8/3 : ℝ) * Real.sqrt ‖f.A p‖ * mass) / Real.sqrt (q.J p)
  have hj : 0 < q.J p := hm.trans_le hJ.1
  have hσ := Real.sqrt_pos_of_pos hj
  have htest : m ^ power α * (Real.sqrt (q.J p) * ztest) ≤ U := by
    unfold ztest U mass
    rw [mul_comm (Real.sqrt (q.J p)),div_mul_cancel₀ _ hσ.ne']
    exact le_of_eq (by ring)
  have hMix := entrance_lower_mixed_pair q t d₀ g x α N e K m ε B C₁ C₂ C₃ Γg Γa ztest U
    hm he he₁ hC₃ hΓg hΓa heq hα hp hN hS hJ hB hC₁ hC₂ hdiff hC hΓgjet hΓajet
    (by unfold ztest mass; positivity) htest
  have hheld := entrance_nonJ_held_time_source_norms q e t d₀ g x α N m ε G₀ K₀ Kₛ Bθ
    hm hJ.1 hJ.2 he he₁ hN (List.length_pos_of_mem hα) heq h hS.1 hg hInv.self_of_nhds.1
    ha hr hG hK₀ hKₛ hBθ
  have hsum := hheld.2.2
  change out ((-(α.count none : ℝ) * g x) • (q.J p • rs + r₀)) = q.J p • es + e₀ at hsum
  rw [map_smul] at hsum
  have hsplit := entrance_nonJ_time_work_actual q t d₀ g x α cut ν hα ht hi hInv
    h hS.1 hg ha h0 hc hv hP hW hR hf hs htilt
  change work = 2 * rate * f.A p (N₀ Z) Z +
    2 * f.A p (N₀ Z) (L (rate • E + (-(α.count none : ℝ) * g x) • out (q.J p • rs + r₀))) at hsplit
  rw [hsum] at hsplit
  have hu : f.U p ∈ Ω := h.valid.ambient
  have herr : m ^ (2*power α) * |work - 2 * rate * f.A p (N₀ Z) Z| ≤ err :=
    lower_nonJ_time_error_bound G W t d₀ g x (lowerTimeSingleton q t d₀ g x α)
      E es e₀ m (power α) rate _ _ _ hm hu hs htilt hd hmult hJ.1 hsplit hMix hheld.2.1 hheld.1
  refine ⟨herr, fun hrate => ?_⟩
  have hmain : 2 * rate * f.A p (N₀ Z) Z ≤ (2*rate / q.J p) * T :=
    lower_signed_principal_mass G W t d₀ g x rate hrate hu htilt hd hj
  have hw : 0 ≤ m ^ (2*power α) := Real.rpow_nonneg hm.le _
  calc
    _ = m ^ (2*power α) * (2 * rate * f.A p (N₀ Z) Z) +
        m ^ (2*power α) * (work - 2 * rate * f.A p (N₀ Z) Z) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmain hw)
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans herr)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_signed_mixed
