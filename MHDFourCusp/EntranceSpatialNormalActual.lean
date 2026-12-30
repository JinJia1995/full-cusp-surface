import MHDFourCusp.EntranceSpatialNormalPaid

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The normal pure spatial input is recovered from its actual
lower equations. Neither a strong-state bound nor a clock-jet
bound is assumed separately in this pairing. -/
theorem entrance_spatial_normal_fine_on_compact_clock
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U) (hrK : ∀ z ∈ K, (symbols e).RegularAt z)
    (t : Point →L[ℝ] ℝ) (g : Point → ℝ) {Kclock : Set Point}
    (hKclock : IsCompact Kclock)
    (hgs : ∀ x ∈ Kclock, ContDiffAt ℝ ∞ g x)
    (hgn : ∀ x ∈ Kclock, g x ≠ 0) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (q : Chart) (d₀ : Point)
        (x : Point) (α : Word) (i : Index) (m ε G A₀ B M L G₀ A₁ : ℝ),
      let β := α.erase i
      let F := affineClock t d₀ g
      let p := F x
      let z := state q ∘ F
      let zN := LowerMatrix.normalized ε ∘ z
      x ∈ Kclock → 0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      zN x ∈ K → StripNorm.UniformTest (symbols e) Top.form K M L → α.length = N → 1 ≤ power α →
      i ∈ α → 3 ≤ N →
      t dt = 1 → t db = 0 → (∀ j : Axis, t (dy j) = 0) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
        D db g y = 0 ∧ g y ≠ 0) →
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
      DifferentiableAt ℝ (nativeAffineWord t d₀ g β (state q)) p →
      (∀ᶠ y in 𝓝 x, q.Valid (F y)) → ContDiffAt ℝ ∞ z x →
      PressureWord.Smooth q p → Normal.Gap (Top.c q p) →
      |(g x)⁻¹| ≤ G → (∀ j, |entranceClockSlope t g j x| ≤ A₀) →
      ‖Recovery.solve ((symbols e).coeff (zN x))‖ ≤ B →
      (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
      (∀ γ : Word, γ.length ≤ N → 2*γ.length ≤ N+1 →
        m ^ low γ * ‖jet γ zN x‖ ≤ U) →
      |g x| ≤ G₀ → 0 ≤ A₁ →
      (∀ y z, |A q p y z| ≤ A₁*(‖y‖*‖z‖)) →
      let H := entranceWordColumn q t d₀ g α p
      let V := ((c q p).Z H, Corrected.B (c q p) H)
      let w := pulledStateJet q F (normalIndex :: β) x
      let S := pulledScaledSize q F ε N m x
      let E := g x • (-(α.count i : ℝ) • frozenFineTest (c q p)
        (step i (entrancePressureOperator q t d₀ g) x (Pi.single normalIndex w)))
      let cN := (symbols e).coeff (zN x)
      m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
        m ^ (-(4/5 : ℝ)) *
          (6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L)*S *
            (G₀*(α.count i : ℝ)*‖fineTestMap cN‖*C₀*max 1 (B*(1+G+A₀+C))*S))) := by
  obtain ⟨C,hC,hrec⟩ := entrance_normal_on_compact_clock e N U hK hU hrK t g hKclock hgs hgn
  obtain ⟨C₀,hC₀,hpair⟩ := entrance_spatial_normal_fine_pair e N U hK hU hrK
  refine ⟨C₀,C,hC₀,hC,?_⟩
  intro q d₀ x α i m ε G A₀ B M L G₀ A₁ β F p z zN hx hm hmin hJ he he₁ heq hznK hTest hN hp
    hi hN₀ ht hb hy hg hInv hL hv hz hs gap hG hA₀ hB hr hLow hG₀ hA₁ hform H V w S E cN
  have ha (j : Axis) : ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x := by
    change ContDiffAt ℝ ∞ (fun y => t y * step (sideIndex j) g y) x
    exact t.contDiff.contDiffAt.mul (step_smooth (hgs x hx) (sideIndex j))
  have hw := hrec q d₀ x α i m ε G A₀ B hx hm hmin hJ he he₁ heq hznK hN hp
    hi hN₀ ht hb hy hg hInv hL hv hz hs gap hG hA₀ hB hr hLow
  exact hpair q t d₀ g x α i m ε M L G₀ A₁ (B*(1+G+A₀+C))
    hm hmin hJ he he₁ heq hTest hznK hi hN ht hv hInv hs hz (hgs x hx) ha hr hLow hG₀ hA₁ hform hw

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_spatial_normal_fine_on_compact_clock
