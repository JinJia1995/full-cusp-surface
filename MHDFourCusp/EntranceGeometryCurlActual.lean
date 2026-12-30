import MHDFourCusp.EntranceGeometryTests
import MHDFourCusp.TestedCurlEntrance

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- The geometric curl bound now takes its test and source from the
actual entrance word and the same amplitude-scaled energy. -/
theorem entrance_geometry_curl_weighted (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hKs : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (N : ℕ) (m ε Γ : ℝ) {e : PressureRows.Eigen} {K : Set Q} {M L : ℝ}
    (he₀ : 0 < ε) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (ha : 0 < α.length) (he1 : ε ≤ 1)
    (P A : ℝ) (hA : 0 ≤ A)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hI : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hmetric : ∀ v u : State, |metric (q.U (affineClock t d₀ g x)) v u| ≤ A *(‖v‖*‖u‖)) :
    let F := affineClock t d₀ g
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) *
      |Top.geometricCurlWork q (Top.entranceWordColumn q t d₀ g α) (F x)| ≤
      m ^ (-(3/10 : ℝ)) *
        (4*A*P^2*(Real.sqrt (L * StripNorm.testedCost M L)*S)*((18*(2:ℝ)^N)*Γ*S)) := by
  let F := affineClock t d₀ g
  let p := F x
  let H := Top.entranceWordColumn q t d₀ g α
  let X := fun j => PressureEnergy.Graph.diff H p j
  let n := fun i : Fin 2 => (X .a).k i - (X (.y i)).j
  let k := fun i j : Fin 2 => (X (.y i)).k j - (X (.y j)).k i
  let w := fun i j : Fin 2 => (X (.y i)).w j - (X (.y j)).w i
  let D₀ : ℝ := 18*(2:ℝ)^N
  have hslots (j : PressureEnergy.Dir) := entrance_column_curl_slots q t d₀ g x α j hf hI hd
  have hweighted := native_affine_word_curls_weighted q t d₀ g x α ht hb hy hg hv hInv
    hl hJ hKs hW hdJ hdK hdW N m ε Γ hm he hΓ hmJ hJ1 hα hf hclockG hclockW
  have hcurl : m ^ (power α + 3/10) * curlSize (q.J p) ε n k w ≤
      D₀ * (Γ * pulledScaledSize q F ε N m x) := by
    dsimp only [curlSize,n,k,w]
    have hj (i : Fin 2) : (X (.y i)).j =
        D (dy i) (nativeAffineWord t d₀ g α q.J) p := (hslots (.y i)).1
    have hka (i : Fin 2) : (X .a).k i =
        D db (nativeAffineWord t d₀ g α (q.K i)) p := (hslots .a).2.1 i
    have hk (i j : Fin 2) : (X (.y i)).k j =
        D (dy i) (nativeAffineWord t d₀ g α (q.K j)) p := (hslots (.y i)).2.1 j
    have hw (i j : Fin 2) : (X (.y i)).w j =
        D (dy i) (nativeAffineWord t d₀ g α (q.W j)) p := (hslots (.y i)).2.2 j
    simp_rw [hka, hj, hk, hw]
    exact hweighted.trans_eq (by dsimp [D₀]; ring)
  intro F' S'
  have hscale := Top.entrance_geometry_test_norm q t d₀ g x α N m hm he₀ heq hTest hK
    ha hα ht hJ1 hv hInv hf
  let S := pulledScaledSize q F ε N m x
  have hC₀ : 0 ≤ Real.sqrt (L * StripNorm.testedCost M L)*S :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB : 0 ≤ D₀*Γ*S := by dsimp [D₀,S,pulledScaledSize]; positivity
  have hgeom : m ^ (power α + 3/10) *
      (ε * (∑ i, |n i|) + ε * (∑ i, ∑ j, |k i j|)) ≤ D₀*Γ*S := by
    have hh : ε * (∑ i, |n i|) + ε * (∑ i, ∑ j, |k i j|) ≤ curlSize (q.J p) ε n k w := by
      unfold curlSize
      exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (w i j)))
    exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hm.le _)).trans
      (by rw [mul_assoc]; exact hcurl)
  exact Top.geometric_curl_work_weighted q H p (power α) m ε P A _ _ hm he he1
    hA hC₀ hB hv.self_of_nhds hc hmetric hscale.1 hscale.2 hgeom

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_geometry_curl_weighted
