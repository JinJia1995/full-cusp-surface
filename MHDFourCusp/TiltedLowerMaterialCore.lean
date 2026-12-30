import MHDFourCusp.TiltedLowerMaterialBalance
import MHDFourCusp.TiltedLowerEndpointSum

/-!
# The normal square and the transported time component

Use one word family, one pressure chart and one clock throughout. The
time component on the right is that of the current in the material
variables. The two input bounds are taken before the last M. They may
be used with a zero second input for terms with a strong bound alone.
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

/-- Here r denotes the compression in the time coordinate of the cut. -/
theorem entrance_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    (v w : Word → State)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    {G₀ L₀ H₀ c Λ₀ A C D ν₀ Δ r S : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hg : 0 < g x) (hr : c*g x*ε ≤ r)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hν : ν = ν₀/ε) (hcut : LowerMatrix.Profile cut (Δ*ε^2))
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c
      (LowerMatrix.imageThreshold Λ₀ A (Fields.endpointCost (Hierarchy.lower N) C D)
        (8 + 12*(L^2*M))) ν₀ Δ) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let I := Hierarchy.lower N
    let W := entranceWordColumn q t d₀ g
    let u := fun α => m ^ power α
    let T := fun α => lowerTiltedMass G (W α) p a
    let Z := fun α => G.Z (W α) p
    let V := ∑ α ∈ I, (u α)^2 * mass G (W α) t d₀ g x
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    |p (some 0)| ≤ Δ*ε^2 →
    f.U p ∈ Ω → (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) →
    (∀ i, |f.K p i| ≤ 1) → (∃ z, z ≠ 0 ∧ f.M p z = 0) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) → ‖f.A p‖ ≤ A →
    (∀ α ∈ I, u α * ‖v α‖ ≤ g x*C*(u α*Real.sqrt (T α) + S)) →
    (∀ α ∈ I, m^(power α-3/5) * (Real.sqrt (q.J p) * ‖w α‖) ≤ g x*D*S) →
    (∑ α ∈ I, (u α)^2 * current G (W α) t d₀ g .t x) = q.J p * V ∧
    f.lowerImageWork p a I u Z (fun α => v α + w α) ≤
      (g x * f.m' p/2) * f.lowerNormalSum p a I u Z + (r/2)*V + (c*g x*ε/2)*S^2 := by
  intro p G f a I W u T Z V hm hj hJ hx hu haxis hk hnull hs hd ha hA hv hw
  obtain ⟨z,hz,hMz⟩ := hnull
  have hνf : f.ν = ν₀/ε := hν
  have hcutf : LowerMatrix.Profile f.cut (Δ*ε^2) := hcut
  have hmult : |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 := by
    rw [Fields.m, hνf]
    exact PressureEnergy.small_cutoff hu haxis hk hz hMz (div_pos hplan.strength he).le
      (hcutf.bound _) (hplan.scale_small he he₁)
  obtain ⟨hV,hcomp,htime⟩ := entrance_mass_sum q t d₀ g cut ν x N m he heq hTest hK
    (hm.le.trans hj) hJ hu hmult hs hd ha
  have hR : 1 ≤ 8 + 12*(L^2*M) := by
    have hM : 0 ≤ M := zero_le_one.trans hTest.major
    linarith only [mul_nonneg (sq_nonneg L) hM]
  have hB : 0 ≤ Fields.endpointCost I C D := by unfold Fields.endpointCost; positivity
  have hE := Fields.endpoint_input_sum I power T v w
    (H := lowerWordMass q t d₀ g cut ν x N m)
    hm hj hJ hg.le hC hD hS le_rfl hv hw
  exact ⟨htime, hplan.image_core he he₁ f p a hνf hcutf hx hu haxis hk hz hMz hs ha
    hA hB hR I u Z (fun α => v α + w α) (fun _ _ => Real.rpow_nonneg hm.le _)
    hg hr hV hcomp hE⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
