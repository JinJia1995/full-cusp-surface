import MHDFourCusp.EntranceNormalLowerPaid
import MHDFourCusp.EntranceNormalRecoveryUnits

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Strong measured normal state of the actual replaced word.
The two tangent inputs and the true normalized lower source are
charged to the same packed energy. No separate source bound is assumed. -/
theorem entrance_normal_strong_paid
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U) (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
        (x : Point) (α : Word) (i : Index) (m ε Γ G A₀ B : ℝ),
      let β := α.erase i
      let F := affineClock t d₀ g
      let p := F x
      let z := state q ∘ F
      let zN := LowerMatrix.normalized ε ∘ z
      let a := fun y (j : Axis) => t y * D (dy j) g y
      0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      zN x ∈ K → α.length = N → 1 ≤ power α →
      i ∈ α → 3 ≤ N →
      t dt = 1 → t db = 0 → (∀ j : Axis, t (dy j) = 0) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
        D db g y = 0 ∧ g y ≠ 0) →
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
      DifferentiableAt ℝ (nativeAffineWord t d₀ g β (state q)) p →
      ContDiffAt ℝ ∞ g x → (∀ j, ContDiffAt ℝ ∞ (fun y => a y j) x) →
      (∀ᶠ y in 𝓝 x, q.Valid (F y)) → ContDiffAt ℝ ∞ z x →
      PressureWord.Smooth q p → Normal.Gap (Top.c q p) →
      |(g x)⁻¹| ≤ G → (∀ j, |entranceClockSlope t g j x| ≤ A₀) →
      ‖Recovery.solve ((symbols e).coeff (zN x))‖ ≤ B →
      (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
      (∀ γ : Word, γ.length ≤ N → 2*γ.length ≤ N+1 →
        m ^ low γ * ‖jet γ zN x‖ ≤ U) → 0 ≤ Γ →
      (∀ (ν : ClockBranch) (γ : Word), γ.length ≤ N →
        ‖jet γ (clockScalar (F := Grad Q →L[ℝ] Rows)
          (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
      let S := pulledScaledSize q F ε N m x
      m^(power α+3/10) * ‖(pulledStateJet q F (normalIndex::β) x).2.2‖ ≤
        B*(1+G+A₀+C₀+Γ*C₁)*S := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hsource⟩ := entrance_normal_lower_paid e N U hK hU hrK
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro q t d₀ g x α i m ε Γ G A₀ B β F p z zN a hm hmin hJ he he₁ heq hznK hN hp
    hi hN₀ ht hb hy hg hInv hL hgv ha hv hz hs gap hG hA₀ hB hr hLow hΓ hClock S
  let X := PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g β) p
  let E := StripNorm.rowError (Top.c q p) X
  let V := (q.J p • Recovery.tangent X,ε • Recovery.geometry X)
  let w := (pulledStateJet q F (normalIndex::β) x).2.2
  let s := m^(power α+3/10)
  let C := 1+G+A₀
  let D := C₀+Γ*C₁
  have hrem := Recovery.removed hi hN
  have hlen : β.length+1 = N := hrem.1
  have hβt : β.count none ≤ α.count none := hrem.2
  have hβ : 2 ≤ β.length := by omega
  obtain ⟨hd,h0,hdb,hn⟩ := hg.self_of_nhds
  have hV : s*‖V‖ ≤ C*S :=
    entrance_normal_tangent_budget q t d₀ g x α i N m ε G A₀ hi hN ht hb hy
      hd h0 hdb hInv hL hz hm hmin hJ hG hA₀
  have hE : s*‖(E.v,E.compat)‖ ≤ D*S :=
    hsource q t d₀ g x α β m ε Γ hm hmin hJ he he₁ heq hznK hN hp
      (by omega) (by omega) hβt ht hb hy hg hInv hL hgv ha hv hz hr hLow hΓ hClock
  have hrec := entrance_tilted_normal_recover q t d₀ g x β ht hb hy hg hgv ha hv hInv hL hs hz hβ gap
  have hrow := entrance_commuted_rows_actual q t d₀ g x β ht hb hy hg hgv ha hv hInv hL hs hz hβ
  dsimp only at hrec hrow
  rw [← hrow] at hrec
  have hw : w = (gradient (jet β z) x normalIndex).2.2 := by
    change (jet (normalIndex :: β) z x).2.2 = (step normalIndex (jet β z) x).2.2
    rw [jet_cons,commute hz]
  have hu := recover_actual_normal_units q p e ε he.ne' heq hr.self_of_nhds
    (q.J p • Recovery.tangent X) (Recovery.geometry X) (E.v,E.compat)
  let A := Recovery.solve ((symbols e).coeff (zN x))
  have hw' : w = A (V.1,V.2,E.v,E.compat) := by
    rw [hw,hrec]
    exact hu
  have hs₀ : 0 ≤ s := Real.rpow_nonneg hm.le _
  have hB₀ := (norm_nonneg A).trans hB
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hCost : s * ‖(V.1,V.2,E.v,E.compat)‖ ≤ (C+D)*S := by
    have hw₀ : ‖(V.1,V.2,E.v,E.compat)‖ =
        max ‖V‖ ‖(E.v,E.compat)‖ := by
      rw [Prod.norm_def,Prod.norm_def,Prod.norm_def V]
      change max ‖V.1‖ (max ‖V.2‖ ‖(E.v,E.compat)‖) =
        max (max ‖V.1‖ ‖V.2‖) ‖(E.v,E.compat)‖
      exact (max_assoc _ _ _).symm
    rw [hw₀,mul_max_of_nonneg _ _ hs₀]
    calc
      _ ≤ max (C*S) (D*S) := max_le_max hV hE
      _ ≤ C*S+D*S := max_le (le_add_of_nonneg_right (by dsimp [D]; positivity))
        (le_add_of_nonneg_left (by
          dsimp [C]
          have hG₀ : 0 ≤ G := (abs_nonneg _).trans hG
          have hA := (abs_nonneg _).trans (hA₀ 0)
          positivity))
      _ = _ := by ring
  change s * ‖w‖ ≤ B*(1+G+A₀+C₀+Γ*C₁)*S
  rw [hw']
  calc
    _ ≤ s*(B*‖(V.1,V.2,E.v,E.compat)‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hs₀
    _ = B*(s*‖(V.1,V.2,E.v,E.compat)‖) := by ring
    _ ≤ B*((C+D)*S) := mul_le_mul_of_nonneg_left hCost hB₀
    _ = _ := by dsimp [C,D]; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normal_strong_paid
