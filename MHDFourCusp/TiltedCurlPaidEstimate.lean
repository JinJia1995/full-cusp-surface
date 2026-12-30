import MHDFourCusp.TiltedCurlPaidWeights
import MHDFourCusp.TiltedCurlPaidTest

/-!
# Cost of the normal curl at every positive order

The two transverse directions give two scalar commutators. The source
pays the clock shift and the test pays exactly a square root of the
actual spacing. Neither cost uses the derivative of the multiplier.
In particular the estimate also applies outside the central interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

theorem entrance_normal_curl_source
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P Γ : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hclock : ∀ (i : Axis) (β : Word), 0 < β.length → β.length ≤ N →
      |jet β (entranceClockSlope t g i) x| ≤ Γ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    m ^ (power α + curlShift α) * ‖lowerNonJCurl (G.c p) (Graph.diff W p)‖ ≤
      2 * P^3 * ε * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  intro F p G W
  let X := Graph.diff W p
  let u := m ^ (power α + curlShift α)
  let T := (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hn (i : Axis) : u * (ε * |normalCurl X i|) ≤ T := by
    have hid : normalCurl X i =
        -lowerClock (entranceClockSlope t g i) α (step none (q.J ∘ F)) x :=
      entrance_normal_curl_eq q t d₀ g x α i ht hb hy hg hv hi (hl i) hz hd
    rw [hid, abs_neg]
    exact normal_clock_weight q F x α N m ε Γ _ hm he hΓ hmJ hJ1 hα hz (hl i) (hclock i)
  have hsum : u * (ε * ∑ i, |normalCurl X i|) ≤ 2*T := by
    rw [Fin.sum_univ_two, mul_add, mul_add, two_mul]
    exact add_le_add (hn 0) (hn 1)
  have hsource := lower_nonJ_curl_size (G.c p) X P ε hP h.M h.C h.V
  calc
    _ ≤ u * (P^3 * (ε^2 * ∑ i, |normalCurl X i|)) :=
      mul_le_mul_of_nonneg_left hsource hu
    _ = P^3 * ε * (u * (ε * ∑ i, |normalCurl X i|)) := by ring
    _ ≤ P^3 * ε * (2*T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * P^3 * ε * T := by ring

def normalCurlCost (N : ℕ) (P A Γ : ℝ) :=
  16 * A * curlColumnCost P * P^3 * (2:ℝ)^N * Γ

theorem normalCurlCost_nonneg (N : ℕ) {P A Γ : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ) : 0 ≤ normalCurlCost N P A Γ := by
  unfold normalCurlCost curlColumnCost
  positivity

private theorem weighted_test {m ε P A Γ g J b s X Y S W : ℝ} {N : ℕ}
    (hm : 0 < m) (hA : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hw : W ≤ 8*A*X*(|g| * Y))
    (h₁ : m^b*(Real.sqrt J*X) ≤ curlColumnCost P * S)
    (h₂ : m^(b+s)*Y ≤ 2*P^3*ε*((2:ℝ)^N*(Γ*S))) :
    Real.sqrt J * m^s * ((m^b)^2 * W) ≤ |g| * ε * normalCurlCost N P A Γ * S^2 := by
  have hc : 0 ≤ curlColumnCost P * S :=
    (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) hx)).trans h₁
  have hw' := mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_nonneg hm.le _) hy) hc
  calc
    _ ≤ Real.sqrt J * m^s * ((m^b)^2 * (8*A*X*(|g| * Y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (by positivity)
    _ = 8*A * |g| * ((m^b*(Real.sqrt J*X)) * (m^(b+s)*Y)) := by
      rw [Real.rpow_add hm]
      ring
    _ ≤ 8*A * |g| * ((curlColumnCost P*S) * (2*P^3*ε*((2:ℝ)^N*(Γ*S)))) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by unfold normalCurlCost; ring

/-- Local bound with the spacing price left on the test side. -/
theorem entrance_curl_weighted
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P Γ : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hclock : ∀ (i : Axis) (β : Word), 0 < β.length → β.length ≤ N →
      |jet β (entranceClockSlope t g i) x| ≤ Γ)
    (hlen : 0 < α.length) (A : ℝ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ‖f.A p‖ ≤ A →
    Real.sqrt (q.J p) * m ^ curlShift α *
      ((m ^ power α)^2 * |curlRow G W p a (g x)|) ≤
        |g x| * ε * normalCurlCost N P A Γ * (pulledScaledSize q F ε N m x)^2 := by
  intro F p G W f a hs ha hmult hA
  let E := lowerNonJCurl (G.c p) (Graph.diff W p)
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have h₁ := entrance_curl_test q t d₀ g x α N m ε P hm he he₁ ht hi hmJ hJ1 hlen hα h cut ν
  have h₂ := entrance_normal_curl_source q t d₀ g cut ν x α N m ε P Γ ht hb hy hg hv hi
    hl hz hd hm he hΓ hmJ hJ1 hα h hclock
  have hw : |curlRow G W p a (g x)| ≤ 8*A*‖G.Z W p‖*(|g x| * ‖E‖) := by
    refine (lowerWork_norm G W p a (g x • E) hv.self_of_nhds.ambient hs ha hmult).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num)) (norm_nonneg _)) (by positivity)
  exact weighted_test hm hA₀ (norm_nonneg (G.Z W p)) (norm_nonneg E) hw h₁ h₂

/-- With an exterior bound J ≥ j₀ the constant uses j₀ directly.
Taking j₀ to be the minimum m instead gives the worst exponent 4/5. -/
theorem normal_curl_price {m J j₀ s δ W B : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (hj₀ : 0 < j₀) (hj : j₀ ≤ J) (hs : s ≤ δ) (hw : 0 ≤ W)
    (h : Real.sqrt J * m^s * W ≤ B) :
    W ≤ m^(-δ) * B / Real.sqrt j₀ := by
  have h₁ := mul_le_mul (Real.sqrt_le_sqrt hj) (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hs)
    (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hw).trans h
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos hj₀)).mpr
  calc
    _ = m^(-δ) * (Real.sqrt j₀ * m^δ * W) := by
      rw [Real.rpow_neg hm.le]
      have hδ := (Real.rpow_pos_of_pos hm δ).ne'
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hm.le _)

theorem normal_curl_price_minimum {m J s δ W B : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (hj : m ≤ J) (hs : s ≤ δ) (hw : 0 ≤ W)
    (h : Real.sqrt J * m^s * W ≤ B) :
    W ≤ m^(-δ-1/2) * B := by
  refine (normal_curl_price hm hm₁ hm hj hs hw h).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_sub hm]
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
