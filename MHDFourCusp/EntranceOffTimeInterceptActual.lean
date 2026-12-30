import MHDFourCusp.EntranceOffTimeIntercept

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

theorem fine_pair_abs_le_offtime_intercept (A : LocalEnergy.Form State) (V E : TestBlock) (C : ℝ)
    (hC : 0 ≤ C) (hA : ∀ u v, |A u v| ≤ C*(‖u‖*‖v‖)) :
    |2*A V.1 E.1 + ∑ i, 2*A (V.2 i) (E.2 i)| ≤ 6*C*(‖V‖*‖E‖) := by
  have h (y z : State) (hy : ‖y‖ ≤ ‖V‖) (hz : ‖z‖ ≤ ‖E‖) :
      |2*A y z| ≤ 2*(C*(‖V‖*‖E‖)) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left ((hA y z).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hy hz (norm_nonneg _) (norm_nonneg _)) hC)) (by norm_num)
  have h₀ := h _ _ (norm_fst_le V) (norm_fst_le E)
  have hi (i : Fin 2) := h _ _
    ((norm_le_pi_norm V.2 i).trans (norm_snd_le V))
    ((norm_le_pi_norm E.2 i).trans (norm_snd_le E))
  rw [Fin.sum_univ_two]
  refine ((abs_add_le _ _).trans (add_le_add h₀ ((abs_add_le _ _).trans
    (add_le_add (hi 0) (hi 1))))).trans_eq ?_
  ring

/-- The actual time intercept in the fine signed divergence is an
integrable error. The existing top density supplies both tests; no
additional weak input or eigenvector derivative is postulated. The
remaining normalized coefficient bound is uniform on a compact
regular parameter range by `interceptOp_uniform_first`. -/
theorem entrance_offtime_intercept_actual_pair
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
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₁ →
    ‖step i θ x‖ ≤ B →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (none :: α.erase i) x
    let r := step i (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let E := g x • (-(α.count i : ℝ) • frozenFineCLM (c q p) r)
    let c₁ := (symbols e).coeff (θ x).1
    let C := G * (α.count i : ℝ) * ‖frozenFineCLM c₁‖ * K₁ * B
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      m ^ (-(4/5 : ℝ)) * (6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L) * S * (C*S))) := by
  intro F p z a θ hK₁ hB H V w r E c₁ C S
  let U := Real.sqrt (L*StripNorm.testedCost M L) * S
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hα := List.length_pos_of_mem hiα
  have hweight := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hi hq
  have hp := entrance_offtime_intercept_pair_paid q e t d₀ g x α i N m ε G K₁ B U ‖V‖
    hm hmin hJ he he₁ hN.le hiα heq hq hg hi.self_of_nhds.1 ha hr hG (norm_nonneg _) hU hweight hK₁ hB
  change m ^ (2*power α) * (‖V‖ * ‖E‖) ≤ m ^ (-(4/5 : ℝ)) * (U * (C*S)) at hp
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁) * (‖V‖ * ‖E‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le_offtime_intercept (A q p) V E A₁ hA₁ hform) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m ^ (2*power α) * (‖V‖ * ‖E‖)) := by ring
    _ ≤ 6*A₁ * (m ^ (-(4/5 : ℝ)) * (U * (C*S))) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) hA₁)
    _ = _ := by dsimp [U]; ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_offtime_intercept_actual_pair
