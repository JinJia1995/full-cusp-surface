import MHDFourCusp.TiltedMovingSoftGeom
import MHDFourCusp.TiltedMovingSoftSide
import MHDFourCusp.TiltedMovingSoftCurl
import MHDFourCusp.TiltedGeometryPaidSum

/-!
# Geometric curl and coefficient costs below the corrected order
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff
open Top (lowerClockSlope entranceWordColumn geometricCurlWork)
open PressureEnergy (Graph Col)
theorem geometry_curl_components_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) :
    let F := affineClock t d₀ g
    let X := Graph.diff (entranceWordColumn q t d₀ g α) (F x)
    m ^ (power α + 3/10) * (ε * (∑ i, |normalCurl X i|) +
      ε * (∑ i, ∑ j, |transverseCurlK X i j|)) ≤
      (18 * (2:ℝ)^N) * (normalClockSize t g N x * plainSize q F ε N m x) := by
  intro F X
  let Γ := normalClockSize t g N x
  let T := (2:ℝ)^N * (Γ * plainSize q F ε N m x)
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
    exact weaken hm hm₁ (add_le_add_left (curlShift_le α) _)
      (mul_nonneg he (abs_nonneg _))
      (normal_clock_at q F x α N m ε Γ _ hm he (normalClockSize_nonneg t g N x)
        hm₁ hmJ hJ1 hα hz (hl i) (clock_letter_bound t g N x i))
  have hn' : w * (ε * ∑ i, |normalCurl X i|) ≤ 2*T := by
    rw [Fin.sum_univ_two,mul_add,mul_add,two_mul]
    exact add_le_add (hn 0) (hn 1)
  have hk := side_curl_at q t d₀ g x α N m ε ht hb hy hg hgi hi h₀ hb₀
    hq hm he hm₁ hmJ hJ1 hα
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

theorem geometry_curl_word_at (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P A : ℝ)
    {e : Eigen} {K : Set Q} {M L : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (ha : 0 < α.length) (hα : α.length ≤ N)
    (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let S := plainSize q F ε N m x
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
  have hG := Top.plain_geometry_test_norm q t d₀ g x α N m hm he heq hTest hK
    ha hα ht hJ1 hv hi hz
  have hE := geometry_curl_components_at q t d₀ g x α N m ε ht hb hy hg hgi hi h₀ hb₀
    hq hm he.le hm₁ hmJ hJ1 hα
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hΓ := normalClockSize_nonneg t g N x
  have hh := Top.geometric_curl_work_weighted q H p (power α) m ε P A
    (Real.sqrt (L * StripNorm.testedCost M L) * S)
    ((18 * (2:ℝ)^N) * (normalClockSize t g N x * S)) hm he.le he₁
    hA₀ (by positivity) (by positivity) hq.valid hc hmetric hG.1 hG.2 hE
  exact hh.trans_eq (by unfold geometryCurlPrice; ring)

theorem geometry_curl_total_at (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (N : ℕ) (m ε P A : ℝ)
    {e : Eigen} {K : Set Q} {M L : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hN : 0 < N) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let H := entranceWordColumn q t d₀ g
    let S := plainSize q F ε N m x
    (∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
      |geometricCurlWork q (H α) (F x)|) ≤
      ((Hierarchy.positive N).card : ℝ) * geometryCurlPrice N P A M L *
        normalClockSize t g N x * m ^ (-(3/10:ℝ)) * S^2 := by
  intro F H S
  let X := geometryCurlPrice N P A M L * normalClockSize t g N x * m ^ (-(3/10:ℝ)) * S^2
  refine (Finset.sum_le_sum (g := fun _ => X) ?_).trans_eq ?_
  · intro α hα
    obtain ⟨ha,hn⟩ := primal_positive_lengths hN α hα
    exact geometry_curl_word_at q t d₀ g x α N m ε P A ht hb hy hg hgi hi h₀ hb₀
      hq hm he he₁ hm₁ hmJ hJ1 ha hn heq hTest hK hc hA
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold X
    ring

theorem geometry_coefficient_total_at (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (N : ℕ) (m w ε D P L B : ℝ)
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
    (hw : 0 < w) (hm : 0 < m) (hi : m ≤ q.J (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let H := entranceWordColumn q t d₀ g
    (∑ α ∈ Hierarchy.positive N, w^(2*power α) *
      |geometryCoefficient q (H α) (F x)|) ≤
      Hierarchy.geoCost P L B / ε^7 * m ^ (-(1:ℝ)/2) *
        (plainSize q F ε N w x)^2 := by
  intro F H
  have hden : 0 ≤ plainDensity q F ε N w x := by
    exact Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hw.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hm.le.trans hi)))
  unfold plainSize
  rw [Real.sq_sqrt hden,plainDensity,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro α _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (geometry_coefficient_word q t d₀ g x α (N+1) m ε D P L B
    ht hinv hq he he₁ heq hD hv hs hL hk hd hJ hb hm hi) (Real.rpow_nonneg hw.le _)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_curl_components_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_curl_word_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_curl_total_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_coefficient_total_at
