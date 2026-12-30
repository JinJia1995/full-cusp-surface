import MHDFourCusp.EntranceSignedSingleton
import MHDFourCusp.EntranceCurlRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Remove only the time singleton. The remaining rows are constructed
before testing and retain the endpoint, spatial, and Leibniz terms. -/
def withoutTimeSingleton (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) : Rows :=
  let u := state q ∘ affineClock t d₀ g
  let P := entrancePressureOperator q t d₀ g
  jet α (forcing q.e ∘ u) x - jet α P x (gradient u x) -
    clockOther α P u x - interior 2 α P (gradient u) x

def finePressureError (e : PressureEnergy.Errors) : Block := (e.v,e.compat,e.k)

theorem finePressureError_extract (r : Rows) : finePressureError (extract r) = fine r := rfl

/-- Isolate the signed term on the actual commuted row. The leading
term already includes the one clock lapse; the remainder is explicit,
not obtained by subtracting a proposed leading term from divergence. -/
theorem entrance_actual_fine_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hgv : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let H := Top.entranceWordColumn q t d₀ g α
    let X := PressureEnergy.Graph.diff H p
    let w := jet α z x
    let rest := q.J p • step none
      (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    g x • finePressureError (StripNorm.rowError (Top.c q p) X) =
      ((α.count none : ℝ) * (-D dt (q.J ∘ F) x)) •
        fineTuple (explicitJTimeFine (Top.c q p) (clockInput (a x) (H p))) +
      (g x • fine (withoutTimeSingleton q t d₀ g x α) + (-(α.count none : ℝ) * g x) • rest) := by
  let F := affineClock t d₀ g
  let u := state q ∘ F
  let P := entrancePressureOperator q t d₀ g
  let r := withoutTimeSingleton q t d₀ g x α
  let v := step none P x (Pi.single none (jet α u x))
  have he := entrance_commuted_rows_actual q t d₀ g x α ht hb hy hg hgv ha hv hInv hL h hq hα
  dsimp only at he ⊢
  rw [he, finePressureError_extract]
  have hr : jet α (forcing q.e ∘ u) x - jet α P x (gradient u x) -
      α.count none • v - clockOther α P u x - interior 2 α P (gradient u) x =
       r - α.count none • v := by
    dsimp only [r, withoutTimeSingleton]
    abel
  rw [hr, map_sub, map_nsmul, smul_sub]
  have hs := entrance_fine_word_signed q t d₀ g x α ht hInv h hq hgv ha
  dsimp only at hs
  simp only [neg_smul, smul_neg] at hs
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  rw [sub_eq_add_neg, hs]
  rw [show -(α.count none : ℝ)*D dt (q.J ∘ F) x =
    (α.count none : ℝ)*(-D dt (q.J ∘ F) x) by ring]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_actual_fine_split
