import MHDFourCusp.EntranceNormalStrongPaid
import MHDFourCusp.EntranceClockUniform

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- A prescribed smooth clock supplies the complete clock-jet
budget for the actual strong normal estimate. Thus the remaining
low jet assumptions here concern the real MHD state only. -/
theorem entrance_normal_on_compact_clock
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U) (hrK : ∀ z ∈ K, (symbols e).RegularAt z)
    (t : Point →L[ℝ] ℝ) (g : Point → ℝ) {Kclock : Set Point}
    (hKclock : IsCompact Kclock)
    (hgs : ∀ x ∈ Kclock, ContDiffAt ℝ ∞ g x)
    (hgn : ∀ x ∈ Kclock, g x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : Chart) (d₀ : Point)
        (x : Point) (α : Word) (i : Index) (m ε G A₀ B : ℝ),
      let β := α.erase i
      let F := affineClock t d₀ g
      let p := F x
      let z := state q ∘ F
      let zN := LowerMatrix.normalized ε ∘ z
      x ∈ Kclock → 0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      zN x ∈ K → α.length = N → 1 ≤ power α →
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
      let S := pulledScaledSize q F ε N m x
      m^(power α+3/10) * ‖(pulledStateJet q F (normalIndex::β) x).2.2‖ ≤
        B*(1+G+A₀+C)*S := by
  obtain ⟨Γ,hΓ,hcl⟩ := entrance_clock_uniform t g N hKclock hgs hgn
  obtain ⟨C₀,C₁,hC₀,hC₁,hest⟩ := entrance_normal_strong_paid e N U hK hU hrK
  refine ⟨C₀+Γ*C₁,add_nonneg hC₀ (mul_nonneg hΓ hC₁),?_⟩
  intro q d₀ x α i m ε G A₀ B β F p z zN hx hm hmin hJ he he₁ heq hznK hN hp
    hi hN₀ ht hb hy hg hInv hL hv hz hs gap hG hA₀ hB hr hLow S
  have ha (j : Axis) : ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x := by
    change ContDiffAt ℝ ∞ (fun y => t y * step (sideIndex j) g y) x
    exact t.contDiff.contDiffAt.mul (step_smooth (hgs x hx) (sideIndex j))
  have hh := hest q t d₀ g x α i m ε Γ G A₀ B hm hmin hJ he he₁ heq hznK hN hp
    hi hN₀ ht hb hy hg hInv hL (hgs x hx) ha hv hz hs gap hG hA₀ hB hr hLow hΓ (hcl x hx)
  exact hh.trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normal_on_compact_clock
