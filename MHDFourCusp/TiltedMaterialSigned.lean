import MHDFourCusp.TiltedMaterialBackground
import MHDFourCusp.TiltedLowerDivergenceCore

/-!
# The signed core after the change of transverse variables

The time identity and both signed coercive terms are unchanged. Only
the Z background and the two explicit row inputs are passed on.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem signed_replacement {ι : Type} (I : Finset ι) (u B Z R Y : ι → ℝ)
    (X E C L : ℝ)
    (hX : X ≤ (∑ i ∈ I, (u i)^2 * (B i + R i)) + E)
    (hB : ∀ i ∈ I, (u i)^2 * |B i - Z i| ≤ C + L * Y i) :
    X ≤ (∑ i ∈ I, (u i)^2 * (Z i + R i)) + E +
      (I.card : ℝ) * C + L * (∑ i ∈ I, Y i) := by
  have hs : (∑ i ∈ I, (u i)^2 * (B i + R i)) ≤
      ∑ i ∈ I, ((u i)^2 * (Z i + R i) + (C + L * Y i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := (mul_le_mul_of_nonneg_left (le_abs_self (B i - Z i)) (sq_nonneg (u i))).trans
      (hB i hi)
    linarith only [h]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  linarith only [hX,hs]

theorem TransportData.of_test
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (m : ℝ)
    {e : Eigen} {ε M L P A B : ℝ} {K : Set Q}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg₂ : ContDiffAt ℝ 2 g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) → ‖G.fields.A p‖ ≤ A →
    G.FrameC1 p → CutBounds G t d₀ g x B →
    TransportData q t d₀ g cut ν x m ε P A B (Real.sqrt (L^2*M)) := by
  intro p G hm hj hJ hd ha hA hG hB
  exact ⟨he,he₁,hm,hj,hJ,ht,hb,hy,hg₂,h0,hgb,hi,hg',hv,hz,h,hd,ha,hA,hB,hG,
    Real.sqrt_nonneg _,entrance_lower_projection he heq hTest hK (hm.le.trans hj) hJ⟩

theorem entrance_transverse_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    {G₀ L₀ H₀ c Λ₀ A P ν₀ Δ B : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hg : 0 < g x) (hr : c*g x*ε ≤ - D dt (q.J ∘ affineClock t d₀ g) x)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg₂ : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (hq : Smooth q (affineClock t d₀ g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hz : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y)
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
    let H := fun α => zBackground G (W α) t d₀ g x
    let Y := fun α => totalLoad G (W α) p (g x) (u α)
    let D₀ := Real.sqrt (L^2*M)
    let D₁ := fun α => totalDiv (current G (W α) t d₀ g) x
    G.FrameC1 p → (∀ α ∈ I, Graph.ColumnC1 (W α) p) → CutBounds G t d₀ g x B →
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    (∑ α ∈ I, (u α)^2 * D₁ α) +
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V ≤
        (∑ α ∈ I, (u α)^2 * (H α + rowRemainder G (W α) p a (g x))) +
        (c*g x*ε/2)*S^2 +
        (I.card : ℝ) * (spatialLoss m * (transverseCost A P B D₀ * S^2)) +
        2 * loadCost A P * S * (∑ α ∈ I, Y α) := by
  intro p G f a I W u Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA S r H Y D₀ D₁ hG hW hB
  have d := TransportData.of_test q t d₀ g cut ν x m he he₁ heq hTest hK
    ht hb hy hg₂ h0.self_of_nhds hgb hg' hv hi hz h hm hj hJ hd ha hA hG hB
  have hc := entrance_divergence_core q t d₀ g cut ν x N m he he₁ heq hTest hK hg hr ht hb hy
    hg₂ h0 hgb hq hv hi hz.self_of_nhds h hν hcut hplan hm hj hJ hx hu haxis hk hnull hs hd ha
    hA hG hW
  refine ⟨hc.1, signed_replacement I u (fun α => background G (W α) t d₀ g x) H
    (fun α => rowRemainder G (W α) p a (g x)) Y _ _ _ _ hc.2 ?_⟩
  intro α hα
  exact d.background_bound α N (List.length_pos_of_ne_nil (Finset.mem_erase.mp hα).1)
    (Hierarchy.below hα) (hW α hα)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
