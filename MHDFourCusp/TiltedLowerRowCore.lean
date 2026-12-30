import MHDFourCusp.TiltedLowerCoefficientCore

/-!
# Removing the coefficient column in the actual Q row

The remainder uses the row error of the actual derivatives of the
commuted column. Its normal compatibility equation contains the
normal curl with a minus sign. This identity holds in degree one too.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp
open PressureRows (Chart Axis Eigen)
open Recovery.Product
open PressureEnergy (Fields)

open Filter Topology
open PressureRows (clockChange)
open Divergence (dt)
open scoped ContDiff

open PressureEnergy (Graph Col)
open PressureRows (D)

/-- Work of the row that enters the corrected divergence. -/
def fullRow (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) :=
  let b := G.c p
  let X := Graph.diff W p
  lowerWork G W p a (g • b.M (b.Q (lowerCurlRows b X) (W p) (G.change p)))

/-- Keep the ordinary equations and the normal curl together. -/
def rowRemainder (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) :=
  let b := G.c p
  let X := Graph.diff W p
  let e := lowerNativeRows b X
  lowerWork G W p a (g • b.M (e.v + ∑ i, b.C i (e.compat i - normalCurl X i • b.V)))

theorem row_difference (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) :
    let Y := lowerWork G W p a
    let b := G.c p
    let δ := G.change p .a
    fullRow G W p a g - rowRemainder G W p a g =
      Y (g • lowerNonJCoeffState b (W p) δ) + Y (g • lowerNonJCoeffGeom b (W p) δ) := by
  intro Y b δ
  let e := lowerCurlRows b (Graph.diff W p)
  let R := e.v + ∑ i, b.C i (e.compat i)
  change Y (g • b.M (R + b.T (W p) δ)) - Y (g • b.M R) = _
  rw [map_add, lower_nonJ_coeff_split, smul_add, map_add, add_sub_cancel_left,
    smul_add, map_add]

theorem entrance_row_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    {G₀ L₀ H₀ c Λ₀ A P ν₀ Δ : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hg : 0 < g x) (hr : c*g x*ε ≤ - D dt (q.J ∘ affineClock t d₀ g) x)
    (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hν : ν = ν₀/ε) (hcut : LowerMatrix.Profile cut (Δ*ε^2))
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c
      (LowerMatrix.imageThreshold Λ₀ A (Fields.endpointCost (Hierarchy.lower N) (coefficientCost P M L) 0)
        (8 + 12*(L^2*M))) ν₀ Δ) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let I := Hierarchy.lower N
    let W := entranceWordColumn q t d₀ g
    let u := fun α => m ^ power α
    let Z := fun α => G.Z (W α) p
    let V := ∑ α ∈ I, (u α)^2 * mass G (W α) t d₀ g x
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    |p (some 0)| ≤ Δ*ε^2 →
    f.U p ∈ Ω → (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) →
    (∀ i, |f.K p i| ≤ 1) → (∃ z, z ≠ 0 ∧ f.M p z = 0) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) → ‖f.A p‖ ≤ A →
    let S := pulledScaledSize q (affineClock t d₀ g) ε N m x
    let r := -D dt (q.J ∘ affineClock t d₀ g) x
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    (∑ α ∈ I, (u α)^2 *
      |fullRow G (W α) p a (g x) - rowRemainder G (W α) p a (g x)|) ≤
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V + (c*g x*ε/2)*S^2 := by
  intro p G f a I W u Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA S r
  have hbound := entrance_coefficient_core q t d₀ g cut ν x N m he he₁ heq hTest hK
    hg hr ht hv hi hz h hν hcut hplan hm hj hJ hx hu haxis hk hnull hs hd ha hA
  refine ⟨hbound.1, le_trans (le_of_eq ?_) hbound.2⟩
  apply Finset.sum_congr rfl
  intro α _
  rw [row_difference]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
