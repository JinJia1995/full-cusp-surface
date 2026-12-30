import MHDFourCusp.TiltedEntranceClock
import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.TiltedCurlSigns

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)

def entranceClockSlope (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (i : Axis)
    (z : Point) : ℝ := t z * D (dy i) g z / g z

theorem affine_clock_spatial_steps {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (H : Point → Y) (i : Axis)
    (ht : t dt = 1) (hb : t db = 0) (hi : t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hH : DifferentiableAt ℝ H (affineClock t d₀ g x)) :
    step normalIndex (H ∘ affineClock t d₀ g) x = D db H (affineClock t d₀ g x) ∧
    dividedClockStep (entranceClockSlope t g i) (sideIndex i) (H ∘ affineClock t d₀ g) x =
      D (dy i) H (affineClock t d₀ g x) := by
  have he : H ∘ (fun z => clockChange t dt g z+d₀) =ᶠ[𝓝 x] H ∘ affineClock t d₀ g :=
    Filter.EventuallyEq.rfl
  have h := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x H
    (H ∘ affineClock t d₀ g) ht hb hi hg h0 hgb hn hH he
  exact ⟨h.2.1.symm,h.2.2.symm⟩

/-- The three uncommuted identities in the divided derivatives of the
actual affine pullback. These are the germs used by the clock curl lemmas. -/
theorem affine_clock_native_curl_germs (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    :
    let F := affineClock t d₀ g
    let l := entranceClockSlope t g
    (∀ i : Axis, step normalIndex (q.K i ∘ F) =ᶠ[𝓝 x]
      dividedClockStep (l i) (sideIndex i) (q.J ∘ F)) ∧
    (∀ i j : Axis, dividedClockStep (l i) (sideIndex i) (q.K j ∘ F) =ᶠ[𝓝 x]
      dividedClockStep (l j) (sideIndex j) (q.K i ∘ F)) ∧
    (∀ i j : Axis, dividedClockStep (l i) (sideIndex i) (q.W j ∘ F) =ᶠ[𝓝 x]
      dividedClockStep (l j) (sideIndex j) (q.W i ∘ F)) := by
  constructor
  · intro i
    filter_upwards [hg,hv] with z ⟨hg0,hgt,hgn,hn⟩ hz
    exact (affine_clock_spatial_steps t d₀ g z (q.K i) i ht hb (hy i) hg0 hgt hgn hn (hz.K_D dt i).diff).1.trans
      (((native_spatial_compatibility q _ hz).1 i).trans
        (affine_clock_spatial_steps t d₀ g z q.J i ht hb (hy i) hg0 hgt hgn hn (hz.J_D dt).diff).2.symm)
  constructor
  · intro i j
    filter_upwards [hg,hv] with z ⟨hg0,hgt,hgn,hn⟩ hz
    exact (affine_clock_spatial_steps t d₀ g z (q.K j) i ht hb (hy i) hg0 hgt hgn hn (hz.K_D dt j).diff).2.trans
      (((native_spatial_compatibility q _ hz).2.1 i j).trans
        (affine_clock_spatial_steps t d₀ g z (q.K i) j ht hb (hy j) hg0 hgt hgn hn (hz.K_D dt i).diff).2.symm)
  · intro i j
    filter_upwards [hg,hv] with z ⟨hg0,hgt,hgn,hn⟩ hz
    exact (affine_clock_spatial_steps t d₀ g z (q.W j) i ht hb (hy i) hg0 hgt hgn hn (hz.W_D dt j).diff).2.trans
      (((native_spatial_compatibility q _ hz).2.2 i j).trans
        (affine_clock_spatial_steps t d₀ g z (q.W i) j ht hb (hy j) hg0 hgt hgn hn (hz.W_D dt i).diff).2.symm)

end MHDFourCusp.MHD.PressureWord
