import MHDFourCusp.TiltedLowerRowCore

/-!
# Signed sum on the central region

At a point of the pulled chart B is the background in the divergence
formula. The input is an equality for each word. The only source left
in the right hand side of the estimate, apart from B and the scaled
size, is the ordinary row with its actual normal curl.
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

private theorem signed_sum {ι : Type} (I : Finset ι) (u D Q T B Y W : ι → ℝ)
    (k r E : ℝ)
    (he : ∀ i ∈ I, D i + k * Q i + r * T i = B i + Y i)
    (hw : (∑ i ∈ I, (u i)^2 * |Y i - W i|) ≤
      (k/2)*(∑ i ∈ I, (u i)^2 * Q i) + (r/2)*(∑ i ∈ I, (u i)^2 * T i) + E) :
    (∑ i ∈ I, (u i)^2 * D i) + (k/2)*(∑ i ∈ I, (u i)^2 * Q i) +
      (r/2)*(∑ i ∈ I, (u i)^2 * T i) ≤ (∑ i ∈ I, (u i)^2 * (B i + W i)) + E := by
  have hq :
      (∑ i ∈ I, (u i)^2 * D i) + k*(∑ i ∈ I, (u i)^2 * Q i) +
        r*(∑ i ∈ I, (u i)^2 * T i) ≤
      (∑ i ∈ I, (u i)^2 * (B i + W i)) + ∑ i ∈ I, (u i)^2 * |Y i - W i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h₁ : D i + k * Q i + r * T i ≤ B i + W i + |Y i-W i| := by
      rw [he i hi]
      linarith only [le_abs_self (Y i-W i)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (u i))]
  linarith only [hq,hw]

theorem entrance_signed_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    (B : Word → ℝ)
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
    let L₁ := Ring.inverse (f.lowerClockMatrix p a)
    let Q₁ := fun α => f.A p (f.M p (Z α)) (L₁ (f.M p (Z α)))
    let T := fun α => mass G (W α) t d₀ g x
    let D₁ := fun α => totalDiv (current G (W α) t d₀ g) x
    (∀ α ∈ I, D₁ α + (g x * f.m' p)*Q₁ α + r*T α =
      B α + fullRow G (W α) p a (g x)) →
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    (∑ α ∈ I, (u α)^2 * D₁ α) +
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V ≤
        (∑ α ∈ I, (u α)^2 * (B α + rowRemainder G (W α) p a (g x))) +
        (c*g x*ε/2)*S^2 := by
  intro p G f a I W u Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA S r L₁ Q₁ T D₁ heq₁
  have hbound := entrance_row_core q t d₀ g cut ν x N m he he₁ heq hTest hK
    hg hr ht hv hi hz h hν hcut hplan hm hj hJ hx hu haxis hk hnull hs hd ha hA
  exact ⟨hbound.1, signed_sum I u D₁ Q₁ T B (fun α => fullRow G (W α) p a (g x))
    (fun α => rowRemainder G (W α) p a (g x)) (g x * f.m' p) r
    ((c*g x*ε/2)*S^2) heq₁ hbound.2⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
