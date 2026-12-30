import MHDFourCusp.TiltedCurlPaidTotal
import MHDFourCusp.TiltedCurlPaidClock

/-!
# Uniform normal-curl estimate on a fixed entrance box

The clock contributes one ε. The physical residual contributes a
second ε after the commutator hits the scaled spacing. The constant
is chosen before the amplitude, the chart, the multiplier plan and
the least spacing. No lower bound on the multiplier derivative is
needed, including outside the central interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

private theorem uniform_curl_cost {g ε Γ R B H T : ℝ}
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (hg : |g| ≤ H) (hΓ : 0 ≤ Γ)
    (hb : Γ ≤ ε * B) (ht : 0 ≤ T) :
    |g| * ε * Γ * R * (Real.sqrt T)^2 ≤ H * B * R * ε^2 * T := by
  rw [Real.sq_sqrt ht]
  have hH := (abs_nonneg _).trans hg
  calc
    _ ≤ H * ε * (ε * B) * R * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hg hε) hb hΓ (mul_nonneg hH hε)) hR) ht
    _ = _ := by ring

/-- At the central interval the worst loss is m^(-4/5). The exterior
price uses any lower bound on the actual spacing. At low orders the
central loss is only m^(-1/2). All three bounds have the same constant. -/
theorem normal_curl_uniform
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (N : ℕ) (P A : ℝ)
    {K : Set Point} (hK : IsCompact K) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
      ∀ (q : Chart) (d₀ : Point) (cut : ℝ → ℝ) (ν m : ℝ)
        {G₀ L₀ H₀ c Λ ν₀ Δ : ℝ},
      ν = ν₀/ε → LowerMatrix.Profile cut (Δ*ε^2) →
      LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ →
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let f := (PressureEnergy.Solution.graph q cut ν).fields
      let a := lowerClockSlope t g x
      Smooth q p → 0 < m → m ≤ q.J p → q.J p ≤ 1 → SmallChange.Bounds q p ε P →
      (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) → (∀ i, |f.K p i| ≤ 1) →
      (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
      (∑ i, |a i| ≤ 1/4) → ‖f.A p‖ ≤ A →
      let D := pulledScaledDensity q F ε N m x
      let E := normalCurlTotal q t d₀ g cut ν N m x
      E ≤ m ^ (-(4/5:ℝ)) * (C * ε^2 * D) ∧
      (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J p →
        E ≤ m ^ (-(3/10:ℝ)) * (C * ε^2 * D) / Real.sqrt j₀) ∧
      (N ≤ 16 → E ≤ m ^ (-(1/2:ℝ)) * (C * ε^2 * D)) := by
  obtain ⟨B,hB,hb'⟩ := normal_curl_clock_amplitude t ψ N hN hK hψ
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let H := 1 + max 0 M
  let R := normalCurlFactor N P A
  have hR : 0 ≤ R := normalCurlFactor_nonneg N hP hA
  have hH : 0 ≤ H := add_nonneg zero_le_one (le_max_left _ _)
  refine ⟨H*B*R,by positivity,?_⟩
  intro ε he he₁ x hx hn q d₀ cut ν m G₀ L₀ H₀ c Λ ν₀ Δ hν hcut hplan g F p f a
    hq hm hj hJ h haxis hk hs ha hmetric D E
  have hmul := normal_curl_multiplier q p cut ν he he₁ hq.valid hν hcut hplan haxis hk
  obtain ⟨hg,hgi,hi,h₁,h₂⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hn
  obtain ⟨hout,hcore,hlow⟩ := normal_curl_total q t d₀ g cut ν x N m ε P A hN
    ht hb hy hg hgi hi h₁ h₂ hq hm he.le he₁ hj hJ h hs ha hmul hmetric
  have hD : 0 ≤ D :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hm.le.trans hj)))
  have hgH : |g x| ≤ H := by
    have hm' : |ψ x| ≤ max 0 M := (hM x hx).trans (le_max_right _ _)
    refine (abs_add_le (1:ℝ) (ε*ψ x)).trans ?_
    rw [abs_one,abs_mul,abs_of_pos he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he₁).trans hm')
  have hpaid := uniform_curl_cost he.le hR hgH (normalClockSize_nonneg t g N x)
    (hb' ε he.le he₁ x hx hn) hD
  refine ⟨hcore.trans (mul_le_mul_of_nonneg_left hpaid (Real.rpow_nonneg hm.le _)),?_,?_⟩
  · intro j₀ hj₀ h₀'
    exact (hout j₀ hj₀ h₀').trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpaid (Real.rpow_nonneg hm.le _)) (Real.sqrt_nonneg _))
  · intro hn'
    exact (hlow hn').trans (mul_le_mul_of_nonneg_left hpaid (Real.rpow_nonneg hm.le _))

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
