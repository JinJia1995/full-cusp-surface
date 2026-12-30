import MHDFourCusp.EntranceGeometryTests
import MHDFourCusp.TiltedCurlPaidSideSource
import MHDFourCusp.TiltedCurlPaidClock
import MHDFourCusp.TiltedPrimalPaidSum

/-! The geometric source contains the normal spacing curl and the two
transverse slope curls. All three come from the same native affine
column. No differentiated column above order N is needed. -/

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open PressureEnergy (Graph)
open Divergence (dt)
open Top (entranceWordColumn geometricCurlWork)
open Top.LowerMaterial
open scoped ContDiff

theorem geometry_curl_components
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) :
    let F := affineClock t d₀ g
    let X := Graph.diff (entranceWordColumn q t d₀ g α) (F x)
    m ^ (power α + 3/10) * (ε * (∑ i, |normalCurl X i|) +
      ε * (∑ i, ∑ j, |transverseCurlK X i j|)) ≤
      (18 * (2:ℝ)^N) * (normalClockSize t g N x * pulledScaledSize q F ε N m x) := by
  intro F X
  let Γ := normalClockSize t g N x
  let T := (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)
  let w := m ^ (power α + 3/10)
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hl := normal_curl_slope_smooth t hg hi.self_of_nhds.1
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  have hn (i : Axis) : w * (ε * |normalCurl X i|) ≤ T := by
    have hid : normalCurl X i =
        -lowerClock (entranceClockSlope t g i) α (step none (q.J ∘ F)) x :=
      entrance_normal_curl_eq q t d₀ g x α i ht hb hy hg' hv hi (hl i) hz (hd α)
    rw [hid,abs_neg]
    exact weaken hm (hmJ.trans hJ1) (add_le_add_left (curlShift_le α) _)
      (mul_nonneg he (abs_nonneg _))
      (normal_clock_weight q F x α N m ε Γ _ hm he (normalClockSize_nonneg t g N x)
        hmJ hJ1 hα hz (hl i) (clock_letter_bound t g N x i))
  have hn' : w * (ε * ∑ i, |normalCurl X i|) ≤ 2*T := by
    rw [Fin.sum_univ_two,mul_add,mul_add,two_mul]
    exact add_le_add (hn 0) (hn 1)
  have hk := entrance_side_curl_source q t d₀ g x α N m ε ht hb hy hg hgi hi h₀ hb₀
    hq hm he hmJ hJ1 hα
  let U := fun i j => (X (.y i)).w j - (X (.y j)).w i
  have hk' : w * (ε * ∑ i, ∑ j, |transverseCurlK X i j|) ≤ 16*T := by
    have hbnd : ε * (∑ i, ∑ j, |transverseCurlK X i j|) ≤
        curlSize (q.J (F x)) ε 0 (transverseCurlK X) U := by
      refine (le_add_of_nonneg_left (mul_nonneg he (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        abs_nonneg ((0 : Fin 2 → ℝ) i)))).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (U i j)))
    exact (mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hm.le _)).trans
      (hk.trans_eq (by unfold T Γ; ring))
  rw [mul_add]
  exact (add_le_add hn' hk').trans_eq (by unfold T Γ; ring)

def geometryCurlPrice (N : ℕ) (P A M L : ℝ) :=
  4*A*P^2 * Real.sqrt (L * StripNorm.testedCost M L) * (18 * (2:ℝ)^N)

theorem geometry_curl_word (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P A : ℝ)
    {e : Eigen} {K : Set Q} {M L : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (ha : 0 < α.length) (hα : α.length ≤ N)
    (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let S := pulledScaledSize q F ε N m x
    m ^ (2 * power α) *
      |geometricCurlWork q (entranceWordColumn q t d₀ g α) (F x)| ≤
      geometryCurlPrice N P A M L * normalClockSize t g N x * m ^ (-(3/10:ℝ)) * S^2 := by
  intro F S
  let p := F x
  let H := entranceWordColumn q t d₀ g α
  have hA₀ : 0 ≤ A := (norm_nonneg (Top.A q p)).trans hA
  have hmetric (v u : State) : |metric (q.U p) v u| ≤ A * (‖v‖*‖u‖) := by
    rw [← Real.norm_eq_abs,← mul_assoc]
    exact ((Top.A q p v).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (((Top.A q p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v)))
      (norm_nonneg u))
  obtain ⟨hv,hz,_⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hG := Top.entrance_geometry_test_norm q t d₀ g x α N m hm he heq hTest hK
    ha hα ht hJ1 hv hi hz
  have hE := geometry_curl_components q t d₀ g x α N m ε ht hb hy hg hgi hi h₀ hb₀
    hq hm he.le hmJ hJ1 hα
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hΓ := normalClockSize_nonneg t g N x
  have hh := Top.geometric_curl_work_weighted q H p (power α) m ε P A
    (Real.sqrt (L * StripNorm.testedCost M L) * S)
    ((18 * (2:ℝ)^N) * (normalClockSize t g N x * S)) hm he.le he₁
    hA₀ (by positivity) (by positivity) hq.valid hc hmetric hG.1 hG.2 hE
  exact hh.trans_eq (by unfold geometryCurlPrice; ring)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
