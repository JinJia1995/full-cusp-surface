import MHDFourCusp.EntranceFineImages
import MHDFourCusp.TiltedCellCurrent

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

/-- The separation of the signed time singleton on the true
commuted rows feeds both tested images of the exact physical
divergence. All other terms are displayed without estimates. -/
theorem entrance_signed_current_split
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
    (hα : 2 ≤ α.length) :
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
    let S := explicitJTimeFine c₀ (clockInput (a x) (H p))
    let comp := -(D dt (q.J ∘ F) x)
    let LZ := c₀.JL (fun j => c₀.T (H p) (δ j))
    let LB := fun i => -((H p).k i / c₀.J) •
      Corrected.bracket c₀ (fun j => (δ j).V) (dR q p) (dJ q p)
    let b := (base q).curve H p
    let M := (base q).S p
    totalDiv (affineColumnCurrent q H t d₀ g) x =
      2*(α.count none : ℝ)*comp*(A₀ Z (Coupling.imageZ c₀ S) +
        ∑ i, A₀ (B i) (Coupling.imageB c₀ S i)) +
      (2*A₀ Z (Coupling.imageZ c₀ (pieces rest)) +
        ∑ i, 2*A₀ (B i) (Coupling.imageB c₀ (pieces rest) i)) +
      g x*(2*A₀ Z (Coupling.roughZ c₀ e + LZ + U) +
        (∑ i, 2*A₀ (B i) (Coupling.roughB c₀ e i + LB i + V i)) +
        ColumnFlux.defect b M Z + ∑ i, ColumnFlux.defect b M (B i)) := by
  intro F p z a H X c₀ A₀ e B Z δ U V w rT rest S comp LZ LB b M
  have hFine : g x • finePressureError e = ((α.count none : ℝ)*comp) • fineTuple S + rest :=
    entrance_actual_fine_split q t d₀ g x α ht hb hy hg hgv ha hv hInv hL h hq hα
  obtain ⟨hz,hb'⟩ := entrance_fine_split_images c₀ (finePressureError e) rest (g x)
    ((α.count none : ℝ)*comp) S hFine
  have hz' : g x * A₀ Z (Coupling.imageZ c₀ (pieces (finePressureError e))) =
      ((α.count none : ℝ)*comp) * A₀ Z (Coupling.imageZ c₀ S) +
        A₀ Z (Coupling.imageZ c₀ (pieces rest)) := by
    simpa only [map_smul,smul_eq_mul,map_add] using congrArg (A₀ Z) hz
  have hb'' (i : Axis) : g x * A₀ (B i) (Coupling.imageB c₀ (pieces (finePressureError e)) i) =
      ((α.count none : ℝ)*comp) * A₀ (B i) (Coupling.imageB c₀ S i) +
        A₀ (B i) (Coupling.imageB c₀ (pieces rest) i) := by
    simpa only [map_smul,smul_eq_mul,map_add] using congrArg (A₀ (B i)) (hb' i)
  have div := entrance_word_divergence_rows q t d₀ g x α ht hb hy (hgv.of_le (by decide))
    (hg.mono fun _ hy => hy.2.1) (hg.self_of_nhds.2.2.1) h hH
  have eqDiv : totalDiv (affineColumnCurrent q H t d₀ g) x =
      g x * (2 * A₀ Z (Coupling.imageZ c₀ (pieces (finePressureError e)) + Coupling.roughZ c₀ e + LZ) +
        (∑ i, 2 * A₀ (B i) (Coupling.roughB c₀ e i +
          Coupling.imageB c₀ (pieces (finePressureError e)) i + LB i)) +
        ColumnFlux.defect b M Z + ∑ i, ColumnFlux.defect b M (B i)) +
      2*g x*(A₀ Z U + ∑ i, A₀ (B i) (V i)) := by
    have eZ : c₀.M (e.v + ∑ i, c₀.C i (e.compat i)) + c₀.J • (∑ i, c₀.C i (c₀.ehat e i)) =
        Coupling.imageZ c₀ (pieces (finePressureError e)) + Coupling.roughZ c₀ e := rfl
    have eB (i : Axis) : c₀.J • c₀.ehat e i + c₀.M (e.compat i) - e.k i • c₀.R =
        Coupling.roughB c₀ e i + Coupling.imageB c₀ (pieces (finePressureError e)) i := by
      unfold Coupling.imageB Coupling.roughB
      change _ + _ - _ = _ + (_ - _)
      abel
    change _ = g x*(2*A₀ Z (_+LZ) + (∑ i, 2*A₀ (B i) (_+LB i)) +
      ColumnFlux.defect b M Z + ∑ i, ColumnFlux.defect b M (B i)) + _
    have hx (i : Axis) :
        c₀.J • c₀.ehat e i + c₀.M (e.compat i) - e.k i • c₀.R -
          ((H p).k i / c₀.J) • Corrected.bracket c₀ (fun j => (δ j).V) (dR q p) (dJ q p) =
          Coupling.roughB c₀ e i + Coupling.imageB c₀ (pieces (finePressureError e)) i + LB i := by
      rw [eB,sub_eq_add_neg]
      simp only [LB,neg_smul]
    have hd : totalDiv (affineColumnCurrent q H t d₀ g) x =
        g x * (2 * A₀ Z ((c₀.M (e.v + ∑ i, c₀.C i (e.compat i)) +
            c₀.J • (∑ i, c₀.C i (c₀.ehat e i))) + LZ) +
          (∑ i, 2 * A₀ (B i) (c₀.J • c₀.ehat e i+c₀.M (e.compat i)-e.k i • c₀.R -
            ((H p).k i / c₀.J) • Corrected.bracket c₀ (fun j => (δ j).V) (dR q p) (dJ q p))) +
          ColumnFlux.defect b M Z + ∑ i, ColumnFlux.defect b M (B i)) +
        2*g x*(A₀ Z U + ∑ i, A₀ (B i) (V i)) := by
      simpa only [totalDiv, PressureEnergy.spaceDiv, PressureEnergy.diagonal,
        PressureEnergy.vec, dt, db, dy, Divergence.dx, D, affineColumnCurrent, add_assoc] using div
    simpa only [eZ,hx] using hd
  rw [eqDiv]
  simp only [Fin.sum_univ_two,map_add, mul_add] at ⊢ hz' hb''
  linear_combination 2*hz' + 2*(hb'' 0) + 2*(hb'' 1)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_signed_current_split
