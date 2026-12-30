import MHDFourCusp.EntranceSignedCurrentSplit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Formula (4) applies to the signed image of exactly the same
word as in entrance_signed_current_split. The mixed remainder
keeps the actual nonlinear source and both coefficient hits. -/
theorem entrance_word_actual_mixed_image (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (hα : none ∈ α)
    (ht : t dt = 1) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt (affineClock t d₀ g) z)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hs : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x))) :
    let F := affineClock t d₀ g
    let p := F x
    let d := q.data p
    let c₀ := c q p
    let h := unpackValue (jet α (state q ∘ F) x)
    let H := entranceWordColumn q t d₀ g α p
    let a := fun (i : Axis) z => t z * D (dy i) g z
    let R := nativeRhs q ∘ F
    let β := α.erase none
    let V := projectedLower q.e d h + nonlinear α (valueProjection q.e d.V) (state q ∘ F) x
    let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
      fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -a i z) β (step none R) x) - a i x • V
    let Z := c₀.Z H
    let S := explicitJTimeFine c₀ (clockInput (fun i => a i x) H)
    Coupling.imageZ c₀ S =
      Z - clockD c₀ (fun i => a i x) Z -
      clockρ c₀ (fun i => a i x) • clockT c₀ E +
      clockC c₀ (fun i => a i x) (clockd c₀ E) ∧
    ∀ i, Coupling.imageB c₀ S i =
      a i x • (c₀.P Z - clockT c₀ (c₀.Y H)) := by
  dsimp only
  rw [entranceWordColumn_at q t d₀ g α x ht hInv]
  exact actual_affine_clock_joint_formula q t d₀ g x α hα ht hi hg ha h0 hc hv hP hW hR hs hf

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_word_actual_mixed_image
