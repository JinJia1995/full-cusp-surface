import MHDFourCusp.TestedCurlEntrance
import MHDFourCusp.EntranceCurrentSignedRate
import MHDFourCusp.IntegratedPressure

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph)
open Recovery.Product
open scoped ContDiff

/-- The curl contribution in the signed divergence, evaluated on its actual
entrance column. The time factor occurs once, before taking the absolute value. -/
def entranceCurlWork (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  let H := entranceWordColumn q t d₀ g α
  let X := Graph.diff H p
  let c₀ := c q p
  let A₀ := A q p
  let Z := (base q).Z H p
  let B := Corrected.B c₀ (H p)
  let U := testedCurlZ q p (normalCurl X) (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i)
  let V := testedCurlB q p (normalCurl X) (transverseCurlK X)
  g x * (2*A₀ Z U + ∑ i, 2*A₀ (B i) (V i))

/-- This is the top-order weight, not a comparison with another energy.
Consequently integrating the curl source cannot alter the signed coefficient. -/
theorem entrance_curl_work_bound (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (N : ℕ) (m ε Γ : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length = N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (ha : 0 < α.length) (he1 : ε ≤ 1)
    (P A : ℝ) (hA : 0 ≤ A)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hmetric : ∀ v u : State, |metric (q.U (affineClock t d₀ g x)) v u| ≤ A *(‖v‖*‖u‖)) :
    m ^ (2 * StripNorm.topPower 3 N none α) *
      |entranceCurlWork q t d₀ g α x| ≤
      14 * |g x| * A * P^5 * (18 * (2:ℝ)^N) * Γ * m ^ (-(4/5 : ℝ)) *
        pulledScaledDensity q (affineClock t d₀ g) ε N m x := by
  have hcurl := tested_curl_on_entrance_word q t d₀ g x α ht hb hy hg hv hInv
    hl hJ hK hW hdJ hdK hdW N m ε Γ hm he hΓ hmJ hJ1 hα.le hf hclockG hclockW
    ha he1 P A hA hc hi hd hmetric
  dsimp only at hcurl
  have hw : StripNorm.topPower 3 N none α = power α := by
    rw [← hα] <;> rfl
  have hdensity : 0 ≤ pulledScaledDensity q (affineClock t d₀ g) ε N m x :=
    Finset.sum_nonneg fun β _ =>
      mul_nonneg (Real.rpow_nonneg hm.le _) <|
        (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hm.le.trans hmJ))
  rw [hw]
  unfold entranceCurlWork
  dsimp only
  simp only [Top.A, ← Finset.mul_sum]
  rw [show ∀ G u v : ℝ, G * (2*u + 2*v) = 2*G*(u+v) by intros; ring]
  unfold pulledScaledSize at hcurl
  rw [Real.sq_sqrt hdensity] at hcurl
  exact hcurl

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_curl_work_bound

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product

/-- Sum the actual curl work against the cutoff-square measure on one
fixed cut. The mass on the right includes every positive-order word,
as it does in the pointwise curl estimate. -/
theorem entrance_curl_cut_mass
    (b : Box) (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (N : ℕ) (m ε P A G Γ s : ℝ) (hm : 0 < m)
    (hs : s ∈ Icc b.start b.stop)
    (hD : b.Joint (pulledScaledDensity q (affineClock t d₀ g) ε N m))
    (hC : ∀ α ∈ StripNorm.topWords Index N, b.Joint (entranceCurlWork q t d₀ g α))
    (hbound : ∀ α ∈ StripNorm.topWords Index N, ∀ z ∈ Icc b.lo b.hi,
      m ^ (2 * StripNorm.topPower 3 N none α) *
        |entranceCurlWork q t d₀ g α (event s z)| ≤
        14 * G * A * P^5 * (18 * (2:ℝ)^N) * Γ * m ^ (-(4/5 : ℝ)) *
          pulledScaledDensity q (affineClock t d₀ g) ε N m (event s z)) :
    ∑ α ∈ StripNorm.topWords Index N,
      m ^ (2 * StripNorm.topPower 3 N none α) *
        b.mass (entranceCurlWork q t d₀ g α) s ≤
      (StripNorm.topWords Index N).card *
        (14 * G * A * P^5 * (18 * (2:ℝ)^N) * Γ * m ^ (-(4/5 : ℝ)) *
          b.mass (pulledScaledDensity q (affineClock t d₀ g) ε N m) s) := by
  let D := pulledScaledDensity q (affineClock t d₀ g) ε N m
  let K := 14 * G * A * P^5 * (18 * (2:ℝ)^N) * Γ * m ^ (-(4/5 : ℝ))
  change _ ≤ (StripNorm.topWords Index N).card * (K * b.mass D s)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro α hα
  let w := m ^ (2 * StripNorm.topPower 3 N none α)
  let C := entranceCurlWork q t d₀ g α
  change w * b.mass C s ≤ K * b.mass D s
  rw [← b.mass_const_mul, ← b.mass_const_mul]
  apply setIntegral_mono_on ((hC α hα).const_mul w |>.integrable hs)
    ((hD.const_mul K).integrable hs) measurableSet_Icc
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hm.le _)).trans
    (hbound α hα z hz)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_curl_cut_mass
