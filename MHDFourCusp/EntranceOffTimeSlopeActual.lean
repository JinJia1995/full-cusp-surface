import MHDFourCusp.EntranceOffTimeSlope

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The slope derivative in the signed time singleton uses the
same actual fine tests. Its explicit physical J pays both weak
half-weights, so it adds no inverse spacing loss. -/
theorem entrance_offtime_slope_actual_pair
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₁ B G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hiα : i ∈ α) (hN : α.length = N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) (hA₁ : 0 ≤ A₁)
    (hform : ∀ y z, |A q (affineClock t d₀ g x) y z| ≤ A₁ * (‖y‖ * ‖z‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖step i θ x‖ ≤ B →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (none :: α.erase i) x
    let r := step i (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x
    let E := g x • (-(α.count i : ℝ) • frozenFineCLM (c q p) r)
    let c₁ := (symbols e).coeff (θ x).1
    let C := G * (α.count i : ℝ) * ‖frozenFineCLM c₁‖ * K₁ * B
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * (q.J p * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)|) ≤
      m ^ (-(3/10 : ℝ)) * (6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L) * S * (C*S))) := by
  intro F p z a θ hK₁ hB H V w r E c₁ C S
  let U := Real.sqrt (L*StripNorm.testedCost M L) * S
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hα := List.length_pos_of_mem hiα
  have hweight := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hi hq
  have hp := entrance_offtime_slope_pair_paid q e t d₀ g x α i N m ε G K₁ B U ‖V‖
    hm hmin hJ he he₁ hN.le hiα heq hq hg hi.self_of_nhds.1 ha hr hG (norm_nonneg _) hU hweight hK₁ hB
  change m ^ (2*power α) * (q.J p * (‖V‖ * ‖E‖)) ≤ m ^ (-(3/10 : ℝ)) * (U * (C*S)) at hp
  calc
    _ ≤ m ^ (2*power α) * (q.J p * ((6*A₁) * (‖V‖ * ‖E‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (fine_pair_abs_le (A q p) V E A₁ hA₁ hform) (hm.le.trans hmin)) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m ^ (2*power α) * (q.J p * (‖V‖ * ‖E‖))) := by ring
    _ ≤ 6*A₁ * (m ^ (-(3/10 : ℝ)) * (U * (C*S))) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) hA₁)
    _ = _ := by dsimp [U]; ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_offtime_slope_actual_pair
