import MHDFourCusp.TiltedCellSignedMass
import MHDFourCusp.TiltedRawSignedClock

/-! Put the signed raw-clock rates into the actual current without
changing the energy density or the explicit remainder. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

theorem entrance_word_signed_with_raw_clock
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (Remainder : State) (K critical ratio Qp Qm : ℝ)
    (hcritical : 0 ≤ critical) (hratio : ratio ≤ 101/100)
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
    δ ≤ 1/100 →
    max 0 comp / c.J ≤ ratio*critical+Qp →
    max 0 (-comp) / c.J ≤ Qm →
    2 * (α.count none : ℝ) * comp * (A Z (Z - clockD c a Z + Remainder) + cross) ≤
      2 * (α.count none : ℝ) * ((21/20)*critical + ((1+δ)*Qp+Qm)) *
        affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t x +
      2 * (α.count none : ℝ) * |comp| * |A Z Remainder| := by
  intro F p c A a H Z B cross comp η q₀ δ hδ hplus hminus
  have hδ' : δ ≤ 1 := hδ.trans (by norm_num)
  have hm := affineColumnCurrent_time_nonneg q (entranceWordColumn q t d₀ g α) t d₀ g x hv hSpeed
    (by linarith only [hpos])
  have hδ₀ : 0 ≤ δ := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have hratio' : ratio * (1+δ) ≤ (21/20 : ℝ) :=
    (mul_le_mul_of_nonneg_right hratio (by linarith only [hδ₀])).trans
      ((mul_le_mul_of_nonneg_left (show 1+δ ≤ (101/100 : ℝ) by linarith only [hδ])
        (by norm_num : (0 : ℝ) ≤ 101/100)).trans (by norm_num))
  have hcoef : max 0 comp / c.J * (1+δ) + max 0 (-comp) / c.J ≤
      (21/20)*critical + ((1+δ)*Qp+Qm) := by
    calc
      _ ≤ (ratio*critical+Qp)*(1+δ)+Qm :=
        add_le_add (mul_le_mul_of_nonneg_right hplus (by linarith only [hδ₀])) hminus
      _ = ratio*(1+δ)*critical + ((1+δ)*Qp+Qm) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hratio' hcritical) _
  have hn : 0 ≤ (2 : ℝ) * (α.count none : ℝ) := by positivity
  have he := entrance_word_signed_on_cell_current q t d₀ g x α Remainder K ht hInv hv hc hs hW
    hK hSpeed hpos hsmall hP hδ'
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef hn) hm) _)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_word_signed_with_raw_clock
