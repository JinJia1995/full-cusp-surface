import MHDFourCusp.TiltedCurlPaidEstimate
import MHDFourCusp.EntranceCurlWork

/-!
# The normal part of the corrected top curl

The time test at order N differs from the lower multiplier test.
In its B component the normal curl still lies in the image of M.
The singular correction to B vanishes against that image by the
eigenvector identity. The remaining physical factor is O(ε²).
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

def topNormalRow (q : Chart) (W : Point → Col) (p : Point) (g : ℝ) :=
  let c := Top.c q p
  let X := Graph.diff W p
  let B := Corrected.B c (W p)
  let A := Top.A q p
  g * (2 * A ((base q).Z W p) (lowerNonJCurl c X) +
    ∑ i, 2 * A (B i) (c.M (normalCurl X i • c.V)))

def topSideCurlRow (q : Chart) (W : Point → Col) (p : Point) (g : ℝ) :=
  let c := Top.c q p
  let X := Graph.diff W p
  let B := Corrected.B c (W p)
  let A := Top.A q p
  let k := transverseCurlK X
  let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
  g * (2 * A ((base q).Z W p) (testedCurlZ q p 0 k w) +
    ∑ i, 2 * A (B i) (testedCurlB q p 0 k i))

theorem top_curl_split (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) :
    let p := affineClock t d₀ g x
    let W := entranceWordColumn q t d₀ g α
    entranceCurlWork q t d₀ g α x =
      topSideCurlRow q W p (g x) - topNormalRow q W p (g x) := by
  intro p W
  let X := Graph.diff W p
  let c := Top.c q p
  have hz (k : Axis → Axis → ℝ) (w : Axis → Axis → State) :
      testedCurlZ q p (normalCurl X) k w =
        testedCurlZ q p 0 k w - lowerNonJCurl c X := by
    simp only [c,testedCurlZ, lowerNonJCurl, Pi.zero_apply, zero_smul,
      map_zero, Finset.sum_const_zero, neg_zero, zero_add, sub_eq_neg_add]
  have hb (k : Axis → Axis → ℝ) (i : Axis) :
      testedCurlB q p (normalCurl X) k i =
        testedCurlB q p 0 k i - c.M (normalCurl X i • c.V) := by
    simp only [c,testedCurlB, Pi.zero_apply, zero_smul, neg_zero, zero_add,
      map_add, map_neg, sub_eq_neg_add]
  let k := transverseCurlK X
  let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
  let A := Top.A q p
  let Z := (base q).Z W p
  let B := Corrected.B c (W p)
  change g x * (2 * A Z (testedCurlZ q p (normalCurl X) k w) +
    ∑ i, 2 * A (B i) (testedCurlB q p (normalCurl X) k i)) =
    g x * (2 * A Z (testedCurlZ q p 0 k w) +
      ∑ i, 2 * A (B i) (testedCurlB q p 0 k i)) -
    g x * (2 * A Z (lowerNonJCurl c X) +
      ∑ i, 2 * A (B i) (c.M (normalCurl X i • c.V)))
  simp only [hz,hb,map_sub,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem top_curl_pair (A : LocalEnergy.Form State) (z e : State)
    {r u Z E L : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hA : ‖A‖ ≤ L)
    (hz : r * ‖z‖ ≤ Z) (he : u * ‖e‖ ≤ E) :
    (r*u) * |2 * A z e| ≤ 2 * L * Z * E := by
  have hL := (norm_nonneg A).trans hA
  have hZ := (mul_nonneg hr (norm_nonneg z)).trans hz
  have h₁ : |A z e| ≤ L * ‖z‖ * ‖e‖ := by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm₂ z e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (r*u) * (2 * (L * ‖z‖ * ‖e‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_nonneg hr hu)
    _ = 2 * L * ((r * ‖z‖) * (u * ‖e‖)) := by ring
    _ ≤ 2 * L * (Z * E) := mul_le_mul_of_nonneg_left
      (mul_le_mul hz he (mul_nonneg hu (norm_nonneg _)) hZ) (by positivity)
    _ = _ := by ring

def topNormalCost (N : ℕ) (P A Γ : ℝ) :=
  (20 * P^5 + 8 * P^3) * A * (2:ℝ)^N * Γ

/-- This is the genuine corrected test. The coefficient of the normal
piece gains one amplitude even before using smallness of the clock. -/
theorem entrance_top_normal_weighted
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε P A Γ : ℝ)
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
    (hlen : 0 < α.length) (hα : α.length ≤ N)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hclock : ∀ (i : Axis) (β : Word), 0 < β.length → β.length ≤ N →
      |jet β (entranceClockSlope t g i) x| ≤ Γ)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    Real.sqrt (q.J p) * m ^ curlShift α * ((m ^ power α)^2 * |topNormalRow q W p (g x)|) ≤
      |g x| * ε * topNormalCost N P A Γ * (pulledScaledSize q F ε N m x)^2 := by
  intro F p W
  let c := Top.c q p
  let D := Top.A q p
  let X := Graph.diff W p
  let Z := (base q).Z W p
  let B := Corrected.B c (W p)
  let Y := c.Y (W p)
  let E := lowerNonJCurl c X
  let V := fun i => c.M (normalCurl X i • c.V)
  let r := m ^ power α * Real.sqrt (q.J p)
  let u := m ^ (power α + curlShift α)
  let S := pulledScaledSize q F ε N m x
  let T := (2:ℝ)^N * (Γ * S)
  have hr : 0 ≤ r := mul_nonneg (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP := zero_le_one.trans h.one
  have hcol : W p = StripNorm.column (pulledStateJet q F α x) :=
    (entranceWordColumn_germ q t d₀ g α x ht hi).self_of_nhds
  have htst : (∀ i : Axis, r * ‖Y i‖ ≤ 2*P*S) ∧ r * ‖Z‖ ≤ 5*P^2*S := by
    change (∀ i : Axis, r * ‖c.Y (W p) i‖ ≤ 2*P*S) ∧ r * ‖c.Z (W p)‖ ≤ 5*P^2*S
    rw [hcol]
    exact scaled_word_Y_Z_test_bounds q F x α N m ε P hm he he₁ (hm.le.trans hmJ) hJ1 hlen hα h
  have heZ : u * ‖E‖ ≤ 2*P^3*ε*T :=
    entrance_normal_curl_source q t d₀ g (fun _ => 0) 0 x α N m ε P Γ ht hb hy hg hv hi
      hl hz hd hm he hΓ hmJ hJ1 hα h hclock
  have heV (i : Axis) : u * ‖V i‖ ≤ P^2*ε*T := by
    have hn : u * (ε * |normalCurl X i|) ≤ T := by
      have hid : normalCurl X i =
          -lowerClock (entranceClockSlope t g i) α (step none (q.J ∘ F)) x :=
        entrance_normal_curl_eq q t d₀ g x α i ht hb hy hg hv hi (hl i) hz hd
      rw [hid,abs_neg]
      exact normal_clock_weight q F x α N m ε Γ _ hm he hΓ hmJ hJ1 hα hz (hl i) (hclock i)
    have hv' : ‖normalCurl X i • c.V‖ ≤ |normalCurl X i| * (P*ε^2) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h.V (abs_nonneg _)
    calc
      _ ≤ u * (P * (|normalCurl X i| * (P*ε^2))) :=
        mul_le_mul_of_nonneg_left ((c.M.le_opNorm _).trans
          (mul_le_mul h.M hv' (norm_nonneg _) hP)) hu
      _ = P^2*ε * (u * (ε * |normalCurl X i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have hz' := top_curl_pair D Z E hr hu hA htst.2 heZ
  have hb' (i : Axis) :
      (r*u) * |2 * D (B i) (V i)| ≤ 2*A*(2*P*S)*(P^2*ε*T) := by
    have hc : D (B i) (V i) = D (Y i) (V i) :=
      corrected_test_M_image q p hv.self_of_nhds (W p) i (normalCurl X i • c.V)
    rw [hc]
    exact top_curl_pair D (Y i) (V i) hr hu hA (htst.1 i) (heV i)
  have hsum : (r*u) * |2*D Z E + ∑ i, 2*D (B i) (V i)| ≤
      2*A*(5*P^2*S)*(2*P^3*ε*T) + (2*A*(2*P*S)*(P^2*ε*T) + 2*A*(2*P*S)*(P^2*ε*T)) := by
    rw [Fin.sum_univ_two]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hr hu)).trans ?_
    rw [mul_add]
    apply add_le_add hz'
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hr hu)).trans ?_
    rw [mul_add]
    exact add_le_add (hb' 0) (hb' 1)
  change Real.sqrt (q.J p) * m ^ curlShift α * ((m ^ power α)^2 *
    |g x * (2*D Z E + ∑ i, 2*D (B i) (V i))|) ≤ _
  rw [abs_mul]
  calc
    _ = |g x| * ((r*u) * |2*D Z E + ∑ i, 2*D (B i) (V i)|) := by
      unfold r u
      rw [Real.rpow_add hm]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by
      unfold T S topNormalCost
      ring)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
