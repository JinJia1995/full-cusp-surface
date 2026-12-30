import MHDFourCusp.TiltedCurlPaidSideEstimate
import MHDFourCusp.TiltedCurlPaidClock

/-!
# A uniform constant for the transverse curl

Choose the constant on a fixed compact clock box. The resulting
bound is uniform in the least spacing and gains the clock amplitude.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem sideCurlCost_amplitude (N : ℕ) {P A g Γ H B ε : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ)
    (hg : |g| ≤ H) (hb : Γ ≤ ε * B) :
    sideCurlCost N P A g Γ ≤ sideCurlCost N P A H B * ε := by
  have hH := (abs_nonneg _).trans hg
  unfold sideCurlCost
  rw [abs_of_nonneg hH]
  calc
    _ ≤ 14 * H * A * P^5 * (16 * (2:ℝ)^N) * (ε * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) hA)
        (by positivity)) (by positivity)) hb hΓ (by positivity)
    _ = _ := by ring

theorem top_side_curl_uniform
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (N : ℕ) (P A : ℝ)
    {K : Set Point} (hK : IsCompact K) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
      ∀ (q : Chart) (d₀ : Point) (m : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      Smooth q p → 0 < m → m ≤ q.J p → q.J p ≤ 1 → SmallChange.Bounds q p ε P →
      ‖Top.A q p‖ ≤ A →
      let W := entranceWordColumn q t d₀ g
      let T := StripNorm.topWords Index N
      let v := fun α => m ^ (2 * StripNorm.topPower 3 N none α)
      let E := ∑ α ∈ T, v α * |topSideCurlRow q (W α) p (g x)|
      let S := pulledScaledSize q F ε N m x
      E ≤ C * ε * m ^ (-(4/5:ℝ)) * S^2 ∧ E ≤ C * ε * m ^ (-(9/10:ℝ)) * S^2 := by
  obtain ⟨B,hB,hb'⟩ := normal_curl_clock_amplitude t ψ N hN hK hψ
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let H := 1 + max 0 M
  let L := sideCurlCost N P A H B
  have hL : 0 ≤ L := sideCurlCost_nonneg N H hP hA hB
  let n := ((StripNorm.topWords Index N).card:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨n*L,mul_nonneg hn hL,?_⟩
  intro ε he he₁ x hx hsmall q d₀ m g F p hq hm hj hJ h hmetric W T v E S
  obtain ⟨hg,hgi,hi,h₁,h₂⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hsmall
  obtain ⟨hc,hd⟩ := top_side_curl_total q t d₀ g x N m ε P A ht hb hy hg hgi hi
    h₁ h₂ hq hm he he₁ hj hJ h hmetric
  have hgH : |g x| ≤ H := by
    have hm' : |ψ x| ≤ max 0 M := (hM x hx).trans (le_max_right _ _)
    refine (abs_add_le (1:ℝ) (ε*ψ x)).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he₁).trans hm')
  have hp := sideCurlCost_amplitude N hP hA (normalClockSize_nonneg t g N x)
    hgH (hb' ε he he₁ x hx hsmall)
  have hr : n * sideCurlCost N P A (g x) (normalClockSize t g N x) ≤ n*L*ε :=
    (mul_le_mul_of_nonneg_left hp hn).trans_eq (mul_assoc n L ε).symm
  have hpay (δ : ℝ) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hm.le δ)) (sq_nonneg S)
  exact ⟨hc.trans (hpay _),hd.trans (hpay _)⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
