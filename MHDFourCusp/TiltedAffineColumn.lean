import MHDFourCusp.TiltedEntranceClock
import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.TiltedPulledDensity

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open PressureEnergy (Dir Col)
open scoped ContDiff

/-- The actual pullback of the column flux uses the native positive cut
only for its coefficient and metric curves. Every source and defect on the
right acts on the same column H. -/
theorem actual_affine_clock_column_balance (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hH : (base q).Smooth H (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let b := (base q).curve H p
    let S := (base q).S p
    let Z := (base q).Z H p
    let B := Corrected.B (c q p) (H p)
    let F := columnCurrent q H
    D dt (fun y => F .t (affineClock t d₀ g y) -
      ∑ i : Axis, (t y * D (dy i) g y) * F (.y i) (affineClock t d₀ g y)) x +
    D db (fun y => g y * F .a (affineClock t d₀ g y)) x +
    (∑ i : Axis, D (dy i) (fun y => g y * F (.y i) (affineClock t d₀ g y)) x) =
      g x * (2 * A q p Z ((c q p).JL (fun j => deriv (b j).Z 0)) +
        (∑ i, 2 * A q p (B i) ((c q p).JL (fun j => deriv (Corrected.Bcurve (b j) i) 0))) +
        ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i)) := by
  let p := affineClock t d₀ g x
  have hd := actual_entrance_clock_divergence t db d₀ g x (columnCurrent q H .t)
    (columnCurrent q H .a) (fun i => columnCurrent q H (.y i)) ht hb hy
    hg h0 hgb (columnCurrent_diff q H p h hH .t)
    (columnCurrent_diff q H p h hH .a) (fun i => columnCurrent_diff q H p h hH (.y i))
  exact hd.trans (congrArg (g x * ·)
    ((columnCurrent_native_div q H p h hH).trans (arbitrary_column_balance q H p h hH)))


/-- The native representative of exactly the pulled word. -/
def entranceWordColumn (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (z : Point) : Col :=
  StripNorm.column (jet α (state q ∘ affineClock t d₀ g)
    (clockChange t dt (fun u => (g u)⁻¹) (z-d₀)))

theorem entranceWordColumn_germ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (x : Point) (ht : t dt = 1)
    (hg : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z) :
    entranceWordColumn q t d₀ g α ∘ affineClock t d₀ g =ᶠ[𝓝 x]
      (fun z => StripNorm.column (jet α (state q ∘ affineClock t d₀ g) z)) := by
  have he := PressureRows.entrance_clock_germ t dt d₀ g
    (jet α (state q ∘ affineClock t d₀ g)) x ht hg
  exact he.mono fun z hz => congrArg StripNorm.column hz

theorem entranceWordColumn_at (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (x : Point) (ht : t dt = 1)
    (hg : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z) :
    entranceWordColumn q t d₀ g α (affineClock t d₀ g x) =
      Recovery.Product.valueColumn (unpackValue (jet α (state q ∘ affineClock t d₀ g) x)) :=
  (entranceWordColumn_germ q t d₀ g α x ht hg).self_of_nhds

end MHDFourCusp.MHD.PressureWord.Top
