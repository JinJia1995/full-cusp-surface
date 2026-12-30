import MHDFourCusp.EntranceTimeSlopeActual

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

/-- The two actual fine remainders of the signed time singleton,
tested together. Only the intercept spends an inverse half-power;
the slope term leaves the signed compression coefficient unchanged. -/
theorem entrance_time_fine_remainder_paid
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₀ K₁ B G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : 0 < α.length) (hN : α.length = N) (ht : t dt = 1)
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
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₀ →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖step none θ x‖ ≤ B →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F α x
    let r₀ := step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let r₁ := step none (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x
    let E := g x • (-(α.count none : ℝ) • frozenFineCLM (c q p) (q.J p • r₁ + r₀))
    let c₁ := (symbols e).coeff (θ x).1
    let C := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖
    let S := pulledScaledSize q F ε N m x
    let U := Real.sqrt (L*StripNorm.testedCost M L) * S
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      (6*A₁*(U*((C*K₁*B)*S))) + m ^ (-(1/2 : ℝ)) * (6*A₁*(U*((C*K₀*B)*S))) := by
  intro F p z a θ hK₀ hK₁ hB H V w r₀ r₁ E c₁ C S U
  let A₀ := A q p
  let J := q.J p
  let e₀ := g x • (-(α.count none : ℝ) • frozenFineCLM (c q p) r₀)
  let e₁ := g x • (-(α.count none : ℝ) • frozenFineCLM (c q p) r₁)
  let test := fun v : TestBlock => 2*A₀ V.1 v.1 + ∑ i, 2*A₀ (V.2 i) (v.2 i)
  have h₀ := entrance_time_intercept_actual_pair q t d₀ g x α N m
    hm hmin hJ he he₁ heq hTest hK hα hN ht hv hi hq hg ha hr hG hA₁ hform hK₀ hB
  have h₁ := entrance_time_slope_actual_pair q t d₀ g x α N m
    hm hmin hJ he he₁ heq hTest hK hα hN ht hv hi hq hg ha hr hG hA₁ hform hK₁ hB
  have hEq : E = J • e₁ + e₀ := by
    let n := -(α.count none : ℝ)
    let L := frozenFineCLM (c q p)
    have he : g x • (n • (J • L r₁ + L r₀)) =
        J • (g x • (n • L r₁)) + g x • (n • L r₀) := by
      rw [smul_add,smul_add,smul_comm n J,smul_comm (g x) J]
    change g x • (n • L (J • r₁ + r₀)) = _
    rw [map_add,map_smul]
    exact he
  have hPair : test E = J*test e₁ + test e₀ := by
    rw [hEq]
    simp only [test,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      map_add,map_smul,smul_eq_mul,Fin.sum_univ_two]
    ring
  change m ^ (2*power α) * |test E| ≤ _
  rw [hPair]
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  have hAbs := abs_add_le (J*test e₁) (test e₀)
  rw [abs_mul,abs_of_nonneg hJ₀] at hAbs
  calc
    _ ≤ m ^ (2*power α) * (J * |test e₁| + |test e₀|) :=
      mul_le_mul_of_nonneg_left hAbs (Real.rpow_nonneg hm.le _)
    _ = m ^ (2*power α) * (J * |test e₁|) + m ^ (2*power α) * |test e₀| := mul_add _ _ _
    _ ≤ _ := add_le_add h₁ h₀

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_time_fine_remainder_paid
