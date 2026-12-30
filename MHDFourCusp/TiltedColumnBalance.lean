import MHDFourCusp.TiltedArbitraryBalance

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open PressureEnergy (Dir Col line partialD vec)
open scoped ContDiff

theorem columnCurrent_diff (q : Chart) (H : Point → Col) (x : Point)
    (h : PressureWord.Smooth q x) (hH : (base q).Smooth H x) (j : Dir) :
    DifferentiableAt ℝ (columnCurrent q H j) x := by
  have hB (i : Fin 2) :
      DifferentiableAt ℝ (fun y => Corrected.B (c q y) (H y) i) x := by
      have hk : DifferentiableAt ℝ (fun y => (H y).k i * (q.J y)⁻¹) x :=
        (hH.k i).mul (hH.regular.spacing.inv h.valid.positive.ne')
      have hk' : DifferentiableAt ℝ (fun y => (H y).k i / q.J y) x := by
        simpa only [div_eq_mul_inv] using hk
      exact (hH.Y i).sub (hk'.smul (h.valid.R_D 0).diff)
  have hM := (h.matrix_reg j).differentiableAt le_rfl
  exact ((hM.clm_apply hH.Z).clm_apply hH.Z).add
    (DifferentiableAt.sum (u := Finset.univ)
      (A := fun i y => matrix q j y (Corrected.B (c q y) (H y) i)
        (Corrected.B (c q y) (H y) i))
      (fun i _ => (hM.clm_apply (hB i)).clm_apply (hB i)))

theorem columnCurrent_native_div (q : Chart) (H : Point → Col) (x : Point)
    (h : PressureWord.Smooth q x) (hH : (base q).Smooth H x) :
    D dt (columnCurrent q H .t) x + D db (columnCurrent q H .a) x +
      (∑ i : Axis, D (dy i) (columnCurrent q H (.y i)) x) =
      ColumnFlux.divergence (fun j r => columnCurrent q H j (line x j r)) := by
  have hd (j : Dir) : deriv (fun r => columnCurrent q H j (line x j r)) 0 =
      D (vec j) (columnCurrent q H j) x :=
    PressureEnergy.partial_eq (columnCurrent_diff q H x h hH j) j
  simp only [ColumnFlux.divergence,hd,vec,dt,db,dy,Divergence.dx]

/-- The actual pullback of the column flux uses the native positive cut
only for its coefficient and metric curves. Every source and defect on the
right acts on the same column H. -/
theorem actual_clock_column_balance (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (clockChange t dt g x))
    (hH : (base q).Smooth H (clockChange t dt g x)) :
    let p := clockChange t dt g x
    let b := (base q).curve H p
    let S := (base q).S p
    let Z := (base q).Z H p
    let B := Corrected.B (c q p) (H p)
    let F := columnCurrent q H
    D dt (fun y => F .t (clockChange t dt g y) -
      ∑ i : Axis, (t y * D (dy i) g y) * F (.y i) (clockChange t dt g y)) x +
    D db (fun y => g y * F .a (clockChange t dt g y)) x +
    (∑ i : Axis, D (dy i) (fun y => g y * F (.y i) (clockChange t dt g y)) x) =
      g x * (2 * A q p Z ((c q p).JL (fun j => deriv (b j).Z 0)) +
        (∑ i, 2 * A q p (B i) ((c q p).JL (fun j => deriv (Corrected.Bcurve (b j) i) 0))) +
        ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i)) := by
  let p := clockChange t dt g x
  have hd := actual_clock_divergence t db g x (columnCurrent q H .t)
    (columnCurrent q H .a) (fun i => columnCurrent q H (.y i)) ht hb hy
    hg h0 hgb (columnCurrent_diff q H p h hH .t)
    (columnCurrent_diff q H p h hH .a) (fun i => columnCurrent_diff q H p h hH (.y i))
  exact hd.trans (congrArg (g x * ·)
    ((columnCurrent_native_div q H p h hH).trans (arbitrary_column_balance q H p h hH)))

end MHDFourCusp.MHD.PressureWord.Top
