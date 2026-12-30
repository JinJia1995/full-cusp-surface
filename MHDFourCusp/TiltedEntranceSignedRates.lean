import MHDFourCusp.TiltedSignedBothRates
import MHDFourCusp.TiltedMinimumBudget

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Divergence (dt)
open scoped ContDiff

/-- Sign-safe time pairing on the exact entrance word used by the
affine divergence balance. The speed in the two rates is the same
pulled spacing derivative as in the fixed-cut minimum theorem. -/
theorem entrance_word_signed_two_rates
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
    let pz := clockMass q p a Z
    let pb := ∑ i, clockMass q p a (B i)
    let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a H)) i)
    let comp := -D dt (q.J ∘ F) x
    let η := ∑ i, |a i|
    let q₀ := 1-(7/4 : ℝ)*η
    let δ := η^2*K^2/(2*q₀^2)
    δ ≤ 1 →
    2 * (α.count none : ℝ) * comp * (A Z (Z - clockD c a Z + Remainder) + cross) ≤
      2 * (α.count none : ℝ) * ((max 0 comp / c.J) * (1+δ) + max 0 (-comp) / c.J) *
        (c.J * (pz+pb)) + 2 * (α.count none : ℝ) * |comp| * |A Z Remainder| := by
  let F := affineClock t d₀ g
  let p := F x
  let c := Top.c q p
  let H := Top.entranceWordColumn q t d₀ g α p
  let h := unpackValue (jet α (state q ∘ F) x)
  have he : H = valueColumn h := Top.entranceWordColumn_at q t d₀ g α x ht hInv
  have hV : c.ℓ c.V = 0 := hv.base.residual
  have hr : ∀ i, c.M (c.Ri i) = c.C i c.R := fun i => (hv.slope i).2
  have hw : ∀ i, c.ℓ (H.w i) = 0 := by
    rw [he]
    intro i
    let M := q.e.ℓ.comp (ContinuousLinearMap.fst ℝ State ℝ)
    have hzero : (M ∘ (nativeSide q i ∘ F)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hc.eventually ((hv.gauge (dy i)).mono fun z hz => hz.trans (PressureRows.label_y i))
    have hjet := (jet_congr hzero α).self_of_nhds
    have hz : jet α (fun z => M ((nativeSide q i ∘ F) z)) x = 0 :=
      hjet.trans (jet_zero α)
    calc
      c.ℓ ((valueColumn h).w i) = M (sideValueMap i (jet α (state q ∘ F) x)) := rfl
      _ = M (jet α (nativeSide q i ∘ F) x) :=
        congrArg (fun u => M u) (native_side_word q F x α i hs).symm
      _ = jet α (fun z => M ((nativeSide q i ∘ F) z)) x :=
        (jet_linear (hW i) M α).symm
      _ = 0 := hz
  exact actual_clock_signed_corrected_two_rates q p hv (fun i => t x * D (dy i) g x)
    H Remainder K (-D dt (q.J ∘ F) x) (α.count none) hK hSpeed hpos hsmall ⟨hV,hw,hr⟩ hP

end MHDFourCusp.MHD.PressureWord.Recovery.Product
