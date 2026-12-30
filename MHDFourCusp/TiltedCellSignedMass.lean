import MHDFourCusp.TiltedCellCurrent
import MHDFourCusp.TiltedEntranceSignedRates

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

/-- The density in the signed highest-order pairing is exactly the
 time component integrated by the fixed-cut balance, not just a
 comparable native density. -/
theorem affineColumnCurrent_time_signed (q : Chart) (H : Point → PressureEnergy.Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let a := fun i : Axis => t x * D (dy i) g x
    let Z := (base q).Z H p
    let B := Corrected.B (c q p) (H p)
    affineColumnCurrent q H t d₀ g .t x =
      (c q p).J * (clockMass q p a Z + ∑ i, clockMass q p a (B i)) := by
  intro p a Z B
  change columnCurrent q H .t p - (∑ i, a i * columnCurrent q H (.y i) p) = _
  unfold columnCurrent matrix clockMass
  simp only [ColumnFlux.matrix_time, ColumnFlux.matrix_transverse,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ← show q.J p = (c q p).J from rfl,
    PressureEnergy.Graph.Z, Fin.sum_univ_two, map_sub, map_add, map_smul, A]
  have hD (i : Axis) : (q.frame p).D i = (c q p).D i := rfl
  simp only [hD, Z, B, PressureEnergy.Graph.Z]
  ring

theorem affineColumnCurrent_time_nonneg (q : Chart) (H : Point → PressureEnergy.Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (h : q.Valid (affineClock t d₀ g x))
    (hSpeed : ∀ i : Axis, |q.U (affineClock t d₀ g x) (v i.succ)| +
      ConeSpeed.speed (q.U (affineClock t d₀ g x)) ≤ 7/4)
    (hSlope : (7/4 : ℝ) * ∑ i : Axis, |t x * D (dy i) g x| ≤ 1) :
    0 ≤ affineColumnCurrent q H t d₀ g .t x := by
  rw [affineColumnCurrent_time_signed]
  let p := affineClock t d₀ g x
  let a := fun i : Axis => t x * D (dy i) g x
  have hM (z : State) : 0 ≤ clockMass q p a z :=
    (mul_nonneg (sub_nonneg.mpr hSlope) (sq_nonneg _)).trans
      (clockMass_lower q p h a z hSpeed)
  exact mul_nonneg h.positive.le
    (add_nonneg (hM _) (Finset.sum_nonneg fun i _ => hM _))

theorem entrance_word_signed_on_cell_current
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (Remainder : State) (K : ℝ)
    (ht : t dt = 1)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (hv : q.Valid (affineClock t d₀ g x))
    (hc : ContinuousAt (affineClock t d₀ g) x)
    (hs : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hK : 0 ≤ K)
    (hSpeed : ∀ i : Axis, |q.U (affineClock t d₀ g x) (v i.succ)| +
      ConeSpeed.speed (q.U (affineClock t d₀ g x)) ≤ 7/4)
    (hpos : 0 < 1-(7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x|)
    (hsmall : (∑ i : Axis, |t x * D (dy i) g x|) * (7*K) ≤
      (1-(7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x|)/2)
    (hP : let p := affineClock t d₀ g x
      let c := Top.c q p
      ∀ u, metricLength (q.U p) (c.P u) ≤ K * metricLength (q.U p) u) :
    let F := affineClock t d₀ g
    let p := F x
    let c := Top.c q p
    let A := Top.A q p
    let a := fun i : Axis => t x * D (dy i) g x
    let H := Top.entranceWordColumn q t d₀ g α p
    let Z := c.Z H
    let B := Corrected.B c H
    let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a H)) i)
    let comp := -D dt (q.J ∘ F) x
    let η := ∑ i, |a i|
    let q₀ := 1-(7/4 : ℝ)*η
    let δ := η^2*K^2/(2*q₀^2)
    δ ≤ 1 →
    2 * (α.count none : ℝ) * comp * (A Z (Z - clockD c a Z + Remainder) + cross) ≤
      2 * (α.count none : ℝ) * ((max 0 comp / c.J) * (1+δ) + max 0 (-comp) / c.J) *
        affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t x + 2 * (α.count none : ℝ) * |comp| * |A Z Remainder| := by
  rw [affineColumnCurrent_time_signed]
  exact entrance_word_signed_two_rates q t d₀ g x α Remainder K ht hInv hv hc hs hW
    hK hSpeed hpos hsmall hP

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.affineColumnCurrent_time_signed
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_word_signed_on_cell_current
