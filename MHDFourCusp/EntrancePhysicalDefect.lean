import MHDFourCusp.TiltedAffineColumn

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D HasD Axis dy db)
open PressureEnergy (Dir Col line partialD vec)
open Divergence (dt)

/-- Physical scalar test fluxes. The state column is fixed when a
derivative falls on these coefficient functions. -/
def physMass (q : Chart) (w : State) (p : Point) := A q p w w
def physNormal (q : Chart) (w : State) (p : Point) :=
  A q p w (longitudinal (q.U p) w)
def physSide (q : Chart) (w : State) (i : Axis) (p : Point) :=
  A q p w (transverse i (q.U p) w)

theorem physical_matrix_time (q : Chart) (w : State) (p : Point) :
    matrix q .t p w w = q.J p * physMass q w p :=
  ColumnFlux.matrix_time _ _ _ _

theorem physical_matrix_side (q : Chart) (w : State) (p : Point) (i : Axis) :
    matrix q (.y i) p w w = q.J p * physSide q w i p :=
  ColumnFlux.matrix_transverse _ _ _ _ _

/-- This is the native Piola normal flux. Using the physical speed
identity avoids separate derivatives of the eigenvalue and drift. -/
theorem physical_matrix_normal_germ (q : Chart) (p : Point) (w : State) (h : q.Valid p) :
    (fun y => matrix q .a y w w) =ᶠ[𝓝 p]
      (fun y => physNormal q w y - D dt q.Φ y * physMass q w y -
        ∑ i, q.K i y * physSide q w i y) := by
  filter_upwards [h.germ] with y hphys
  have hspeed := hphys.values.1
  change D dt q.Φ y = (q.frame y).Λ - q.J y * (q.frame y).σ at hspeed
  rw [matrix, ColumnFlux.matrix_normal]
  change q.J y * (q.frame y).σ * A q y w w +
      A q y w ((q.frame y).M w) = _
  rw [PressureRows.Frame.M_apply, hspeed]
  simp only [PressureRows.Frame.A, PressureRows.tilted, physMass, physNormal, physSide,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_sub, map_sum, map_smul, smul_eq_mul]
  have hu : (q.frame y).U = q.U y := rfl
  have hk : (q.frame y).K = fun i => q.K i y := rfl
  rw [hu, hk]
  ring

theorem physical_test_coefficients_differentiable
    (q : Chart) (p : Point) (w : State) (h : PressureWord.Smooth q p) :
    DifferentiableAt ℝ (physMass q w) p ∧ DifferentiableAt ℝ (physNormal q w) p ∧
      ∀ i, DifferentiableAt ℝ (physSide q w i) p := by
  have hw : DifferentiableAt ℝ (fun _ : Point => w) p := differentiableAt_const _
  have hA : DifferentiableAt ℝ (A q) p := h.frame.A.differentiableAt le_rfl
  have hdiag (j : Fin 3) : DifferentiableAt ℝ
      (fun y => A q y w (symbol j (q.U y) w)) p := by
    have hd := ((symbol_smooth j h.valid.ambient).differentiableAt (by simp)).comp p
      (h.valid.state_smooth.differentiableAt (by decide))
    exact (hA.clm_apply hw).clm_apply (hd.clm_apply hw)
  exact ⟨(hA.clm_apply hw).clm_apply hw, hdiag 0, fun i => hdiag i.succ⟩

theorem matrix_curve_test_D (q : Chart) (H : Point → Col) (p : Point) (w : State)
    (h : PressureWord.Smooth q p) (j : Dir) :
    deriv (ColumnFlux.matrixCurve ((base q).curve H p) ((base q).S p) j) 0 w w =
      D (vec j) (fun y => matrix q j y w w) p := by
  let L := ColumnFlux.matrixCurve ((base q).curve H p) ((base q).S p) j
  let M := matrix q j
  let ev := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (State →L[ℝ] ℝ) w)
  have hM : DifferentiableAt ℝ (ev ∘ M) p :=
    ev.differentiableAt.comp p ((h.matrix_reg j).differentiableAt le_rfl)
  have hL : DifferentiableAt ℝ L 0 :=
    PressureEnergy.along_line (F := M) ((h.matrix_reg j).differentiableAt le_rfl) j
  have hv := DifferentiableAt.hasDerivAt (f := L) hL
  have he : HasDerivAt (ev ∘ L) (ev (deriv L 0)) 0 :=
    (ContinuousLinearMap.hasFDerivAt ev (x := L 0)).comp_hasDerivAt (0 : ℝ) hv
  change ev (deriv L 0) = _
  have hf : (fun y => matrix q j y w w) = ev ∘ M := rfl
  rw [hf, D, ← PressureEnergy.partial_eq hM j]
  exact he.deriv.symm

/-- The native coefficient defect is the pulled-back physical
coefficient divergence. All second derivatives of the chart cancel. -/
theorem native_defect_piola (q : Chart) (H : Point → Col) (p : Point) (w : State)
    (h : PressureWord.Smooth q p) :
    let Q := physMass q w
    let N := physNormal q w
    let S := physSide q w
    ColumnFlux.defect ((base q).curve H p) ((base q).S p) w =
      q.J p * (D dt Q p + ∑ i, D (dy i) (S i) p) + D db N p -
        D dt q.Φ p * D db Q p - ∑ i, q.K i p * D db (S i) p := by
  let Q := physMass q w
  let N := physNormal q w
  let S := physSide q w
  let Θ := D dt q.Φ
  obtain ⟨hQ,hN,hS⟩ := physical_test_coefficients_differentiable q p w h
  have ht' : D dt (fun y => matrix q .t y w w) p =
      D dt q.J p * Q p + q.J p * D dt Q p := by
    exact (((HasD.eval (h.valid.J_D dt).diff dt).smul (HasD.eval hQ dt)).congr
      (Eventually.of_forall fun y => (physical_matrix_time q w y).symm)).value
  have hy' (i : Axis) : D (dy i) (fun y => matrix q (.y i) y w w) p =
      D (dy i) q.J p * S i p + q.J p * D (dy i) (S i) p := by
    exact (((HasD.eval (h.valid.J_D (dy i)).diff (dy i)).smul
      (HasD.eval (hS i) (dy i))).congr
      (Eventually.of_forall fun y => (physical_matrix_side q w y i).symm)).value
  have hΘ := (HasD.mixed h.valid.graph db dt).diff
  have hb' : D db (fun y => matrix q .a y w w) p =
      D db N p - (D db Θ p * Q p + Θ p * D db Q p) -
      ∑ i, (D db (q.K i) p * S i p + q.K i p * D db (S i) p) := by
    have hside (i : Axis) := (HasD.eval (h.valid.K_D db i).diff db).smul (HasD.eval (hS i) db)
    exact ((((HasD.eval hN db).sub ((HasD.eval hΘ db).smul (HasD.eval hQ db))).sub
      (HasD.sum hside)).congr (physical_matrix_normal_germ q p w h.valid).symm).value
  have hc₀ : D db Θ p = D dt q.J p := HasD.commute h.valid.graph db dt
  have hc₁ (i : Axis) : D db (q.K i) p = D (dy i) q.J p :=
    HasD.commute h.valid.graph db (dy i)
  unfold ColumnFlux.defect
  simp only [matrix_curve_test_D q H p w h]
  change D dt _ p + D db _ p + (∑ i : Axis, D (dy i) _ p) = _
  simp only [ht', hb', hy', hc₀, hc₁, Fin.sum_univ_two]
  ring

/-- Explicit physical-state contribution to the tested balance. None
of the displayed derivatives hits a spacing, slope, clock or drift. -/
def physicalCoefficientDivergence (q : Chart) (p : Point) (w : State) : ℝ :=
  q.J p * (D dt (physMass q w) p + ∑ i, D (dy i) (physSide q w i) p) +
    D db (physNormal q w) p - D dt q.Φ p * D db (physMass q w) p -
    ∑ i, q.K i p * D db (physSide q w i) p

/-- Replace the whole metric defect on exactly the same pulled-back
highest-order column. The single lapse comes from the prior balance. -/
theorem entrance_word_defect_piola (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (h : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let H := entranceWordColumn q t d₀ g α
    let Z := (base q).Z H p
    let B := Corrected.B (c q p) (H p)
    let b := (base q).curve H p
    let S := (base q).S p
    g x * (ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i)) =
      g x * (physicalCoefficientDivergence q p Z +
        ∑ i, physicalCoefficientDivergence q p (B i)) := by
  dsimp only
  simp only [native_defect_piola q (entranceWordColumn q t d₀ g α)
    (affineClock t d₀ g x) _ h, physicalCoefficientDivergence]

end MHDFourCusp.MHD.PressureWord.Top
