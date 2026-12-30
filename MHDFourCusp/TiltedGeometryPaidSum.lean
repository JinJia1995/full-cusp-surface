import MHDFourCusp.TiltedGeometryPaidCompact
import MHDFourCusp.TiltedGeometryPaidCurl

/-! The coefficient terms are charged directly to the total density.
The geometric curl costs the differentiated clock and three tenths
of a spacing power. Both estimates include the top words. -/

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Top (lowerLapse lowerLapse_derivative entranceWordColumn geometricCurlWork)
open Top.LowerMaterial
open scoped ContDiff

theorem geometry_coefficient_total (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (N : ℕ) (m ε D P L B : ℝ)
    {e : Eigen} {K : Set Q}
    (ht : t dt = 1)
    (hinv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hq : Smooth q (affineClock t d₀ g x))
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε) (hD : 0 ≤ D)
    (hv : StripNorm.GeoRange (symbols e) K D P)
    (hs : StripNorm.GeoFormCost (symbols e) Top.form K D P L)
    (hL : 0 ≤ L) (hk : state q (affineClock t d₀ g x) ∈ K)
    (hd : ∀ j, ‖gradient (state q) (affineClock t d₀ g x) j‖ ≤ D)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hb : |Top.dJ q (affineClock t d₀ g x) .a| ≤
      Real.sqrt (2*B) * Real.sqrt (q.J (affineClock t d₀ g x)))
    (hm : 0 < m) (hi : m ≤ q.J (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let H := entranceWordColumn q t d₀ g
    (∑ α ∈ Hierarchy.positive N, m^(2*power α) *
      |geometryCoefficient q (H α) (F x)|) ≤
      Hierarchy.geoCost P L B / ε^7 * m ^ (-(1:ℝ)/2) *
        (pulledScaledSize q F ε N m x)^2 := by
  intro F H
  have hden : 0 ≤ pulledScaledDensity q F ε N m x := by
    exact Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hm.le.trans hi)))
  unfold pulledScaledSize
  rw [Real.sq_sqrt hden,pulledScaledDensity,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro α _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (geometry_coefficient_word q t d₀ g x α N m ε D P L B
    ht hinv hq he he₁ heq hD hv hs hL hk hd hJ hb hm hi) (Real.rpow_nonneg hm.le _)

theorem geometry_curl_total (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (N : ℕ) (m ε P A : ℝ)
    {e : Eigen} {K : Set Q} {M L : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hN : 0 < N) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let H := entranceWordColumn q t d₀ g
    let S := pulledScaledSize q F ε N m x
    (∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
      |geometricCurlWork q (H α) (F x)|) ≤
      ((Hierarchy.positive N).card : ℝ) * geometryCurlPrice N P A M L *
        normalClockSize t g N x * m ^ (-(3/10:ℝ)) * S^2 := by
  intro F H S
  let X := geometryCurlPrice N P A M L * normalClockSize t g N x * m ^ (-(3/10:ℝ)) * S^2
  refine (Finset.sum_le_sum (g := fun _ => X) ?_).trans_eq ?_
  · intro α hα
    obtain ⟨ha,hn⟩ := primal_positive_lengths hN α hα
    exact geometry_curl_word q t d₀ g x α N m ε P A ht hb hy hg hgi hi h₀ hb₀
      hq hm he he₁ hmJ hJ1 ha hn heq hTest hK hc hA
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold X
    ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
