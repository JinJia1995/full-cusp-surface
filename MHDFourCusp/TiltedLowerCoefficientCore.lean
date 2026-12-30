import MHDFourCusp.TiltedLowerMaterialCore
import MHDFourCusp.TiltedLowerColumnInput

/-!
# Absorption of the two coefficient terms in the commuted identity

The state and geometry terms of the same word are added before taking
the absolute value. The frequency and width can therefore be chosen
with one common constant, independent of ε and of the least spacing.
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

theorem entrance_coefficient_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    {G₀ L₀ H₀ c Λ₀ A P ν₀ Δ r : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hg : 0 < g x) (hr : c*g x*ε ≤ r)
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
    let Y := fun α => lowerWork G (W α) p a
    let δ := G.change p .a
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    (∑ α ∈ I, (u α)^2 * |Y α (g x • lowerNonJCoeffState (G.c p) (W α p) δ) +
      Y α (g x • lowerNonJCoeffGeom (G.c p) (W α p) δ)|) ≤
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V + (c*g x*ε/2)*S^2 := by
  intro p G f a I W u Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA S Y δ
  let v := fun α => g x • (G.c p).T (W α p) δ
  let T := fun α => lowerTiltedMass G (W α) p a
  let C := coefficientCost P M L
  have hC : 0 ≤ C := by
    have hP : 0 ≤ P := zero_le_one.trans h.one
    unfold C coefficientCost lowerWordCost
    positivity
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨z,hz₀,hMz⟩ := hnull
  have hνf : f.ν = ν₀/ε := hν
  have hcutf : LowerMatrix.Profile f.cut (Δ*ε^2) := hcut
  have hmult : |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 := by
    rw [Fields.m, hνf]
    exact PressureEnergy.small_cutoff hu haxis hk hz₀ hMz (div_pos hplan.strength he).le
      (hcutf.bound _) (hplan.scale_small he he₁)
  have hinput (α : Word) (hα : α ∈ I) :
      u α * ‖v α‖ ≤ g x*C*(u α*Real.sqrt (T α)+S) := by
    apply (entrance_coefficient_input q t d₀ g cut ν x α N m hm he he₁ heq hTest hK
      hα ht hJ hv hi hz hg h hs ha hd hmult).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hC he₁) hg.le)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _)) hS)
  have hcore := entrance_core q t d₀ g cut ν x N m v (fun _ => 0) he he₁ heq
    hTest hK hg hr hC (le_refl (0:ℝ)) hS hν hcut hplan hm hj hJ hx hu haxis hk
    ⟨z,hz₀,hMz⟩ hs hd ha hA hinput (by intros; simp)
  refine ⟨hcore.1, le_trans (le_of_eq ?_) hcore.2⟩
  unfold Fields.lowerImageWork
  dsimp only
  apply Finset.sum_congr rfl
  intro α _
  have hw : g x • lowerNonJCoeffState (G.c p) (W α p) δ +
      g x • lowerNonJCoeffGeom (G.c p) (W α p) δ = f.M p (v α + 0) := by
    rw [← smul_add, ← lower_nonJ_coeff_split, add_zero]
    unfold v
    rw [map_smul]
    rfl
  rw [← map_add, hw]
  rfl

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
