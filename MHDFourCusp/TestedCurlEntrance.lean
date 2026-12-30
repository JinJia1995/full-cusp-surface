import MHDFourCusp.TestedCurlPair
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem tested_curl_on_entrance_word (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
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
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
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
    let F := affineClock t d₀ g
    let p := F x
    let H := Top.entranceWordColumn q t d₀ g α
    let X := fun j : PressureEnergy.Dir => PressureEnergy.Graph.diff H p j
    let n := fun i : Fin 2 => (X .a).k i - (X (.y i)).j
    let k := fun i j : Fin 2 => (X (.y i)).k j - (X (.y j)).k i
    let w := fun i j : Fin 2 => (X (.y i)).w j - (X (.y j)).w i
    let c := Top.c q p
    let S := pulledScaledSize q F ε N m x
    m ^ (2 * power α) * |2 * g x * (metric (q.U p) (c.Z (H p)) (testedCurlZ q p n k w) +
      ∑ i, metric (q.U p) (Corrected.B c (H p) i) (testedCurlB q p n k i))| ≤
      14 * |g x| * A * P^5 * (18 * (2:ℝ)^N) * Γ * m ^ (-(4/5 : ℝ)) * S^2 := by
  let F := affineClock t d₀ g
  let p := F x
  let H := Top.entranceWordColumn q t d₀ g α
  let X := fun j => PressureEnergy.Graph.diff H p j
  let n := fun i : Fin 2 => (X .a).k i - (X (.y i)).j
  let k := fun i j : Fin 2 => (X (.y i)).k j - (X (.y j)).k i
  let w := fun i j : Fin 2 => (X (.y i)).w j - (X (.y j)).w i
  let L : ℝ := 18*(2:ℝ)^N
  have hslots (j : PressureEnergy.Dir) := entrance_column_curl_slots q t d₀ g x α j hf hi hd
  have hweighted := native_affine_word_curls_weighted q t d₀ g x α ht hb hy hg hv hInv
    hl hJ hK hW hdJ hdK hdW N m ε Γ hm he hΓ hmJ hJ1 hα hf hclockG hclockW
  have hcurl : m ^ (power α + 3/10) * curlSize (q.J p) ε n k w ≤
      L * (Γ * pulledScaledSize q F ε N m x) := by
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
    exact hweighted.trans_eq (by dsimp [L]; ring)
  have hout := tested_curl_pair_from_physical_size q F x α N m ε P L Γ (g x) A
    n k w hm hmJ hJ1 he he1 hA (by positivity) hΓ ha hα hv.self_of_nhds hc hmetric hcurl
  have hcol : H p = StripNorm.column (pulledStateJet q F α x) :=
    Top.entranceWordColumn_at q t d₀ g α x ht hInv
  dsimp only
  rw [show Top.entranceWordColumn q t d₀ g α (F x) =
    StripNorm.column (pulledStateJet q F α x) from hcol]
  exact hout

end MHDFourCusp.MHD.PressureWord.Recovery.Product
