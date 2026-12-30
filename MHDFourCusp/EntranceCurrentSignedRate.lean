import MHDFourCusp.EntranceMixedImageSameWord
import MHDFourCusp.TiltedCellRawClock

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph totalDiv)
open Recovery.Product
open scoped ContDiff

/-- Convert the actual divergence split to a signed bound with the
same 21/20 coefficient and an explicit unestimated remainder. -/
theorem entrance_current_signed_rate_bound
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
      D db g y = 0 ∧ g y ≠ 0)
    (hgv : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hH : (base q).Smooth (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x))
    (hα : 2 ≤ α.length)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (affineClock t d₀ g) y)
    (hP₀ : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x)))
    (K critical ratio Qp Qm : ℝ) (hK : 0 ≤ K) (hcrit : 0 ≤ critical)
    (hratio : ratio ≤ 101/100)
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
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let H := entranceWordColumn q t d₀ g α
    let X := Graph.diff H p
    let c₀ := c q p
    let A₀ := A q p
    let e := StripNorm.rowError c₀ X
    let B := Corrected.B c₀ (H p)
    let Z := (base q).Z H p
    let δ := (base q).change p
    let U := testedCurlZ q p (normalCurl X) (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i)
    let V := testedCurlB q p (normalCurl X) (transverseCurlK X)
    let w := jet α z x
    let rT := q.J p • step none (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let rest := g x • fine (withoutTimeSingleton q t d₀ g x α) + (-(α.count none : ℝ)*g x) • rT
    let comp := -(D dt (q.J ∘ F) x)
    let LZ := c₀.JL (fun j => c₀.T (H p) (δ j))
    let LB := fun i => -((H p).k i / c₀.J) •
      Corrected.bracket c₀ (fun j => (δ j).V) (dR q p) (dJ q p)
    let b := (base q).curve H p
    let M := (base q).S p
    let η := ∑ i, |a x i|
    let q₀ := 1-(7/4 : ℝ)*η
    let θ := η^2*K^2/(2*q₀^2)
    let J := affineColumnCurrent q H t d₀ g
    let d := q.data p
    let hd := unpackValue w
    let R := nativeRhs q ∘ F
    let β := α.erase none
    let V₀ := projectedLower q.e d hd + nonlinear α (valueProjection q.e d.V) z x
    let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
      fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -a z i) β (step none R) x) - a x i • V₀
    let RM := -(clockρ c₀ (a x) • clockT c₀ E) + clockC c₀ (a x) (clockd c₀ E)
    θ ≤ 1/100 →
    max 0 comp / c₀.J ≤ ratio*critical+Qp →
    max 0 (-comp) / c₀.J ≤ Qm →
    totalDiv J x ≤
      2*(α.count none : ℝ)*((21/20)*critical + ((1+θ)*Qp+Qm)) * J .t x +
      (2*(α.count none : ℝ) * |comp| * |A₀ Z RM| +
        (2*A₀ Z (Coupling.imageZ c₀ (pieces rest)) +
          ∑ i, 2*A₀ (B i) (Coupling.imageB c₀ (pieces rest) i)) +
        g x*(2*A₀ Z (Coupling.roughZ c₀ e + LZ + U) +
          (∑ i, 2*A₀ (B i) (Coupling.roughB c₀ e i + LB i + V i)) +
          ColumnFlux.defect b M Z + ∑ i, ColumnFlux.defect b M (B i))) := by
  intro F p z a H X c₀ A₀ e B Z δ U V w rT rest comp LZ LB b M η q₀ θ J d hd R β V₀ E RM
    hθ hplus hminus
  have hsplit := entrance_signed_current_split q t d₀ g x α ht hb hy hg hgv ha hv hInv hL h hq hH hα
  dsimp only at hsplit
  let S := explicitJTimeFine c₀ (clockInput (a x) (H p))
  have hSigned :
      2*(α.count none : ℝ)*comp*(A₀ Z (Coupling.imageZ c₀ S) +
        ∑ i, A₀ (B i) (Coupling.imageB c₀ S i)) ≤
        2*(α.count none : ℝ)*((21/20)*critical + ((1+θ)*Qp+Qm)) * J .t x +
          2*(α.count none : ℝ) * |comp| * |A₀ Z RM| := by
    by_cases hTime : none ∈ α
    · have hgerm := entrance_word_actual_mixed_image q t d₀ g x α hTime ht hy hgv ha
        (hg.mono fun y hy => hy.2.1) hc hv hInv hP₀ hW hR hq hf
      have hMix : Coupling.imageZ c₀ S = Z-clockD c₀ (a x) Z+RM := by
        have hZ := hgerm.1
        change Coupling.imageZ c₀ S =
          Z-clockD c₀ (a x) Z-(clockρ c₀ (a x) • clockT c₀ E) + clockC c₀ (a x) (clockd c₀ E) at hZ
        rw [hZ]
        dsimp only [RM]
        abel
      rw [hMix]
      exact entrance_word_signed_with_raw_clock q t d₀ g x α RM K critical ratio Qp Qm hcrit hratio
        ht hInv h.valid hc.self_of_nhds hq hW hK hSpeed hpos hsmall hP hθ hplus hminus
    · have hn : α.count none = 0 := List.count_eq_zero_of_not_mem hTime
      simp only [hn,Nat.cast_zero,mul_zero,zero_mul,zero_add,le_refl]
  rw [hsplit]
  linarith only [hSigned]
 
end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_current_signed_rate_bound
