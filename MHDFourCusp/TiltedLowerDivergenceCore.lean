import MHDFourCusp.TiltedLowerRawBalance

/-!
# The lower divergence estimate for the MHD column

Use the exact identity for every lower word. Only the coefficient
derivative in the non-J row is absorbed here. The other row terms
and the material background remain in the conclusion.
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

open PressureEnergy (totalDiv)

open PressureRows (dy db)
open PressureEnergy (Graph)

theorem entrance_divergence_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    {G₀ L₀ H₀ c Λ₀ A P ν₀ Δ : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hg : 0 < g x) (hr : c*g x*ε ≤ - D dt (q.J ∘ affineClock t d₀ g) x)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg₂ : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (hq : Smooth q (affineClock t d₀ g x))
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
    let B := fun α => background G (W α) t d₀ g x
    let D₁ := fun α => totalDiv (current G (W α) t d₀ g) x
    G.FrameC1 p → (∀ α ∈ I, Graph.ColumnC1 (W α) p) →
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    (∑ α ∈ I, (u α)^2 * D₁ α) +
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V ≤
        (∑ α ∈ I, (u α)^2 * (B α + rowRemainder G (W α) p a (g x))) +
        (c*g x*ε/2)*S^2 := by
  intro p G f a I W u Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA S r B D₁ hG hW
  exact entrance_signed_core q t d₀ g cut ν x N m B he he₁ heq hTest hK hg hr ht hv hi
    hz h hν hcut hplan hm hj hJ hx hu haxis hk hnull hs hd ha hA
    (fun α hα => entrance_raw_balance q t d₀ g cut ν x α ht hb hy hg₂ h0 hgb hg.ne' hq
      hG (hW α hα) hs ha)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
