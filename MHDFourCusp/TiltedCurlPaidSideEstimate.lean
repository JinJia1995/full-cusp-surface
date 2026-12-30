import MHDFourCusp.TiltedCurlPaidSideSource
import MHDFourCusp.TiltedCurlPaidTop

/-!
# The actual transverse part of the corrected top test

The source contains J times the W curl in its Z component. In the B
component the singular correction vanishes against the image of M.
Consequently the two state projections account for at most one
half-power of the minimum in total. The clock costs at most 3/10.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

def sideCurlCost (N : ℕ) (P A g Γ : ℝ) :=
  14 * |g| * A * P^5 * (16 * (2:ℝ)^N) * Γ

theorem sideCurlCost_nonneg (N : ℕ) (g : ℝ) {P A Γ : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ) : 0 ≤ sideCurlCost N P A g Γ := by
  unfold sideCurlCost
  positivity

/-- The empty word has no transverse clock defect. -/
theorem entrance_side_curl_zero
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) :
    let W := entranceWordColumn q t d₀ g []
    let p := affineClock t d₀ g x
    topSideCurlRow q W p (g x) = 0 := by
  intro W p
  let X := Graph.diff W p
  let k := transverseCurlK X
  let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hl := normal_curl_slope_smooth t hg hi.self_of_nhds.1
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  have hid (i j : Axis) :=
    entrance_side_curl_eq q t d₀ g x [] i j ht hb hy hg' hv hi hl hz (hd [])
  have hk : k = 0 := by
    funext i j
    exact (hid i j).1.trans (show (0:ℝ) - 0 = 0 by simp)
  have hw : w = 0 := by
    funext i j
    exact (hid i j).2.trans (show (0:State) - 0 = 0 by simp)
  change g x * (2 * Top.A q p ((base q).Z W p) (testedCurlZ q p 0 k w) +
    ∑ i, 2 * Top.A q p (Corrected.B (Top.c q p) (W p) i) (testedCurlB q p 0 k i)) = 0
  rw [hk,hw]
  simp [testedCurlZ,testedCurlB]

theorem entrance_side_curl_weighted
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε P A : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let W := entranceWordColumn q t d₀ g α
    m ^ (2 * power α) * |topSideCurlRow q W (F x) (g x)| ≤
      sideCurlCost N P A (g x) (normalClockSize t g N x) * m ^ (-(4/5:ℝ)) *
        (pulledScaledSize q F ε N m x)^2 := by
  have hΓ := normalClockSize_nonneg t g N x
  have hA₀ := (norm_nonneg (Top.A q (affineClock t d₀ g x))).trans hA
  have hP := zero_le_one.trans h.one
  by_cases hl : 0 < α.length
  case neg =>
    have hz := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hl)
    subst α
    intro F W
    have hzero : topSideCurlRow q W (F x) (g x) = 0 :=
      entrance_side_curl_zero q t d₀ g x ht hb hy hg hgi hi h₀ hb₀ hq
    rw [hzero,abs_zero,mul_zero]
    unfold sideCurlCost
    positivity
  intro F W
  let p := F x
  let X := Graph.diff W p
  let k := transverseCurlK X
  let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
  let c := Top.c q p
  let z := StripNorm.column (pulledStateJet q F α x)
  have hcurl := entrance_side_curl_source q t d₀ g x α N m ε ht hb hy hg hgi hi
    h₀ hb₀ hq hm he hmJ hJ1 hα
  have hmetric (v u : State) : |metric (q.U p) v u| ≤ A * (‖v‖ * ‖u‖) := by
    have hh := (Top.A q p).le_opNorm₂ v u
    rw [Real.norm_eq_abs,mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hp := tested_curl_pair_from_physical_size q F x α N m ε P (16 * (2:ℝ)^N)
    (normalClockSize t g N x) (g x) A 0 k w hm hmJ hJ1 he he₁ hA₀
    (by positivity) hΓ hl hα hq.valid h hmetric hcurl
  have hcol : W p = z := (entranceWordColumn_germ q t d₀ g α x ht hi).self_of_nhds
  change m ^ (2 * power α) *
    |g x * (2 * metric (q.U p) (c.Z (W p)) (testedCurlZ q p 0 k w) +
      ∑ i, 2 * metric (q.U p) (Corrected.B c (W p) i) (testedCurlB q p 0 k i))| ≤ _
  rw [hcol, ← Finset.mul_sum]
  rw [show ∀ G u v : ℝ, G * (2*u + 2*v) = 2*G*(u+v) by intros; ring]
  exact hp

/-- Use the native top powers in the sum. The first inequality is
stronger than the common 9/10 power used by the complete budget. -/
theorem top_side_curl_total
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (N : ℕ) (m ε P A : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let W := entranceWordColumn q t d₀ g
    let T := StripNorm.topWords Index N
    let v := fun α => m ^ (2 * StripNorm.topPower 3 N none α)
    let E := ∑ α ∈ T, v α * |topSideCurlRow q (W α) (F x) (g x)|
    let C := T.card * sideCurlCost N P A (g x) (normalClockSize t g N x)
    let S := pulledScaledSize q F ε N m x
    E ≤ C * m ^ (-(4/5:ℝ)) * S^2 ∧ E ≤ C * m ^ (-(9/10:ℝ)) * S^2 := by
  intro F W T v E C S
  let L := sideCurlCost N P A (g x) (normalClockSize t g N x)
  have hterm (α : Word) (hα : α ∈ T) :
      v α * |topSideCurlRow q (W α) (F x) (g x)| ≤ L * m ^ (-(4/5:ℝ)) * S^2 := by
    have hlen := StripNorm.mem_topWords.mp hα
    have hv : v α = m ^ (2 * power α) := by
      unfold v
      rw [← hlen]
      rfl
    rw [hv]
    exact entrance_side_curl_weighted q t d₀ g x α N m ε P A ht hb hy hg hgi hi h₀ hb₀
      hq hm he he₁ hmJ hJ1 hlen.le h hA
  have hsum : E ≤ C * m ^ (-(4/5:ℝ)) * S^2 := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold C L
    ring
  have hC : 0 ≤ C := by
    have hΓ := normalClockSize_nonneg t g N x
    have hA₀ := (norm_nonneg (Top.A q (affineClock t d₀ g x))).trans hA
    have hP := zero_le_one.trans h.one
    exact mul_nonneg (Nat.cast_nonneg _) (sideCurlCost_nonneg N (g x) hP hA₀ hΓ)
  exact ⟨hsum,hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hm
      (hmJ.trans hJ1) (by norm_num)) hC) (sq_nonneg _))⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
