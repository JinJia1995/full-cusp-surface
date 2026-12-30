import MHDFourCusp.TiltedAffineCurl
import MHDFourCusp.TiltedAffineColumn
import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord

open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

def nativeAffineWord {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (α : Word)
    (L : Point → Y) (z : Point) : Y :=
  jet α (L ∘ affineClock t d₀ g)
    (clockChange t dt (fun u => (g u)⁻¹) (z-d₀))

theorem native_affine_word_steps {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (α : Word)
    (x : Point) (L : Point → Y) (i : Axis)
    (ht : t dt = 1) (hb : t db = 0) (hi : t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α L) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let H := nativeAffineWord t d₀ g α L
    D dt H (F x) = (g x)⁻¹ • step none (jet α (L ∘ F)) x ∧
    D db H (F x) = step normalIndex (jet α (L ∘ F)) x ∧
    D (dy i) H (F x) =
      dividedClockStep (entranceClockSlope t g i) (sideIndex i) (jet α (L ∘ F)) x := by
  exact PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    (nativeAffineWord t d₀ g α L) (jet α (L ∘ affineClock t d₀ g))
    ht hb hi hg h0 hgb hInv.self_of_nhds.1 hL
    (PressureRows.entrance_clock_germ t dt d₀ g (jet α (L ∘ affineClock t d₀ g)) x ht hInv)

/-- These are the nonzero clock defects of the actual inverse-word
components, in native physical derivative slots. -/
theorem native_affine_word_curls (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let HJ := nativeAffineWord t d₀ g α q.J
    let HK := fun i => nativeAffineWord t d₀ g α (q.K i)
    let HW := fun i => nativeAffineWord t d₀ g α (q.W i)
    let l := entranceClockSlope t g
    (∀ i, D db (HK i) (F x) - D (dy i) HJ (F x) =
      -lowerClock (l i) α (step none (q.J ∘ F)) x) ∧
    (∀ i j, D (dy i) (HK j) (F x) - D (dy j) (HK i) (F x) =
      lowerClock (l i) α (step none (q.K j ∘ F)) x -
      lowerClock (l j) α (step none (q.K i ∘ F)) x) ∧
    (∀ i j, D (dy i) (HW j) (F x) - D (dy j) (HW i) (F x) =
      lowerClock (l i) α (step none (q.W j ∘ F)) x -
      lowerClock (l j) α (step none (q.W i ∘ F)) x) := by
  obtain ⟨hgrad,hgt,hgb,_⟩ := hg.self_of_nhds
  obtain ⟨h₁,h₂,h₃⟩ := affine_clock_native_curl_germs q t d₀ g x ht hb hy hg hv
  dsimp only
  constructor
  · intro i
    rw [(native_affine_word_steps t d₀ g α x (q.K i) i ht hb (hy i) hgrad hgt hgb hInv (hdK i)).2.1,
      (native_affine_word_steps t d₀ g α x q.J i ht hb (hy i) hgrad hgt hgb hInv hdJ).2.2]
    exact divided_normal_curl _ _ _ _ _ α (hl i) hJ (hK i) (h₁ i)
  constructor
  · intro i j
    rw [(native_affine_word_steps t d₀ g α x (q.K j) i ht hb (hy i) hgrad hgt hgb hInv (hdK j)).2.2,
      (native_affine_word_steps t d₀ g α x (q.K i) j ht hb (hy j) hgrad hgt hgb hInv (hdK i)).2.2]
    exact divided_side_curl _ _ _ _ _ _ α (hl i) (hl j) (hK i) (hK j) (h₂ i j)
  · intro i j
    rw [(native_affine_word_steps t d₀ g α x (q.W j) i ht hb (hy i) hgrad hgt hgb hInv (hdW j)).2.2,
      (native_affine_word_steps t d₀ g α x (q.W i) j ht hb (hy j) hgrad hgt hgb hInv (hdW i)).2.2]
    exact divided_side_curl _ _ _ _ _ _ α (hl i) (hl j) (hW i) (hW j) (h₃ i j)

end MHDFourCusp.MHD.PressureWord
