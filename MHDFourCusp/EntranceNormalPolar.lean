import MHDFourCusp.EntranceNormalState
import MHDFourCusp.TiltedCompanionLoss

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Cusp.LocalEnergy
open PressureRows (Chart D Axis db)
open Divergence (dt)
open Recovery.Product (metricLength)

def composeNormalForm (A : Form State) (M : PressureRows.Mat) : Form State :=
  ((ContinuousLinearMap.compL ℝ State State ℝ).flip M).comp A

/-- Bilinear normal coefficient, with graph parameters frozen.
Only a derivative of the metric and a derivative of the physical
pencil in its state variable enter. -/
def normalStateSlope (q : Chart) (p : Point) : Form State :=
  let f := q.frame p
  composeNormalForm (D db (A q) p)
    (PressureRows.tilted f.K (q.U p) - D dt q.Φ p • ContinuousLinearMap.id ℝ State) +
  composeNormalForm (A q p) (f.AU (D db q.U p))

theorem physical_normal_bilinear (q : Chart) (p : Point) (w : State)
    (h : PressureWord.Smooth q p) :
    physicalNormalContribution q p w = normalStateSlope q p w w := by
  let f := q.frame p
  let F := D db q.U p
  let u := q.U p
  have hU := PressureRows.HasD.eval (h.valid.state_smooth.differentiableAt (by decide)) db
  have hin : PressureRows.HasD p db (fun y : Point => (q.U y, f.K)) (F,0) :=
    hU.prod (PressureRows.HasD.const p db f.K)
  have hp := PressureRows.HasD.comp (f := fun y : Point => (q.U y, f.K))
    (PressureRows.pencil_D (w := (u, f.K)) h.valid.ambient (F,0)) hin
  have hp' : PressureRows.HasD p db (fun y => PressureRows.tilted f.K (q.U y)) (f.AU F) := by
    apply hp.change
    change f.AU F - (∑ i : Axis, (0 : ℝ) • transverse i u) = f.AU F
    have hz (i : Axis) : (0 : ℝ) • transverse i u = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]
    simp only [hz, Finset.sum_const_zero, sub_zero]
  have hw := PressureRows.HasD.const p db w
  have hv := (hp'.apply hw).sub ((PressureRows.HasD.const p db (D dt q.Φ p)).smul hw)
  have hv' : PressureRows.HasD p db (fun y => PressureRows.tilted f.K (q.U y) w -
      D dt q.Φ p • w) (f.AU F w) := hv.change (by simp)
  have hA : DifferentiableAt ℝ (A q) p := h.frame.A.differentiableAt le_rfl
  have hA' := (PressureRows.HasD.eval hA db).apply hw
  rw [physical_normal_as_state_derivative q p w h]
  have hh := (hA'.apply hv').value
  change D db (frozenNormalFlux q p w) p = _ at hh
  simpa only [map_zero, add_zero] using hh

theorem normal_correction_polarization (N : Form State) (Y R : State) (r : ℝ) :
    N (Y - r • R) (Y - r • R) =
      N Y Y - r * (N Y R + N R Y) + r^2 * N R R := by
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- If the normal physical coefficient is compressive on the
characteristic direction, no separate estimate of k/J is needed for
its upper bound after testing a corrected transverse column. -/
theorem normal_correction_upper (N : Form State) (Y R : State) (r L d y z : ℝ)
    (hd : 0 < d)
    (hY : N Y Y ≤ L*y^2)
    (hYR : |N Y R + N R Y| ≤ 2*L*y*z)
    (hR : N R R ≤ -d*z^2) :
    N (Y - r • R) (Y - r • R) ≤ (L+L^2/d)*y^2 := by
  have hcross : -r * (N Y R + N R Y) ≤ |r| * (2*L*y*z) := by
    calc
      _ ≤ |-r * (N Y R + N R Y)| := le_abs_self _
      _ = |r| * |N Y R + N R Y| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hYR (abs_nonneg r)
  have hdiag := mul_le_mul_of_nonneg_left hR (sq_nonneg r)
  have hYoung : |r| * (2*L*y*z) + r^2*(-d*z^2) ≤ (L^2/d)*y^2 := by
    have hs := mul_nonneg hd.le (sq_nonneg (|r| * z - L*y/d))
    have he : d * (|r| * z - L*y/d)^2 =
        (L^2/d)*y^2 - (|r| * (2*L*y*z) + r^2*(-d*z^2)) := by
      field_simp [hd.ne']
      rw [← sq_abs r]
      ring
    rwa [he, sub_nonneg] at hs
  rw [normal_correction_polarization]
  linarith only [hY, hcross, hdiag, hYoung]

/-- The sign required in the corrected-column estimate follows from
the actual genuine-nonlinearity sign and a J-weighted lower-order
bound. It needs no bound on either derivative of the spacing. -/
theorem physical_normal_sign_from_branch (q : Chart) (p : Point)
    (h : PressureWord.Smooth q p) (g κ : ℝ) (hg : 0 ≤ g)
    (hmain : let f := q.frame p
      f.ΛU f.R ≤ -2*κ)
    (herror : let f := q.frame p
      let R := f.R
      q.J p * (f.ΛU f.V * physMass q R p + f.σ * D db (physMass q R) p) ≤
        κ * physMass q R p) :
    let R := (c q p).R
    g * physicalNormalContribution q p R ≤ - (g*κ) * (metricLength (q.U p) R)^2 := by
  let f := q.frame p
  let R := f.R
  let m := physMass q R p
  have hm : 0 ≤ m := ConeSpeed.metric_nonneg h.valid.ambient _
  have hmass : (metricLength (q.U p) R)^2 = m := Real.sq_sqrt hm
  have hQ := physical_normal_eigenline q p h
  have hF : D db q.U p = f.R + q.J p • f.V := (PressureRows.Chart.F_eq h.valid.positive.ne').symm
  change physicalNormalContribution q p R =
    f.ΛU (D db q.U p) * m + (q.J p*f.σ) * D db (physMass q R) p at hQ
  rw [hF] at hQ
  simp only [map_add, map_smul, smul_eq_mul] at hQ
  have h₀ : f.ΛU R * m ≤ (-2*κ)*m := mul_le_mul_of_nonneg_right hmain hm
  have h₁ : q.J p * (f.ΛU f.V * m + f.σ * D db (physMass q R) p) ≤ κ*m := herror
  have hsum : physicalNormalContribution q p R ≤ -κ*m := by
    rw [hQ]
    linarith only [h₀, h₁]
  change g * physicalNormalContribution q p R ≤ - (g*κ) * (metricLength (q.U p) R)^2
  rw [hmass]
  calc
    _ ≤ g * (-κ*m) := mul_le_mul_of_nonneg_left hsum hg
    _ = _ := by ring

/-- Tested on the actual corrected entrance column, the critical
normal physical-state estimate uses the transverse state but no
inverse spacing. The sign and norm assumptions refer to the same
physical normal coefficient, including its one lapse. -/
theorem entrance_normal_corrected_upper (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (i : Axis)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (L C d : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hd : 0 < d)
    (hNorm : let p := affineClock t d₀ g x
      ‖g x • normalStateSlope q p‖ ≤ L)
    (hMetric : let p := affineClock t d₀ g x
      ∀ w, ‖w‖ ≤ C * metricLength (q.U p) w)
    (hSign : let p := affineClock t d₀ g x
      let R := (c q p).R
      g x * physicalNormalContribution q p R ≤ -d * (metricLength (q.U p) R)^2) :
    let p := affineClock t d₀ g x
    let H := entranceWordColumn q t d₀ g α p
    let K := L*C^2
    g x * physicalNormalContribution q p (Corrected.B (c q p) H i) ≤
      (K+K^2/d)*(metricLength (q.U p) ((c q p).Y H i))^2 := by
  let p := affineClock t d₀ g x
  let H := entranceWordColumn q t d₀ g α p
  let c₀ := c q p
  let N : Form State := g x • normalStateSlope q p
  let D := metricLength (q.U p)
  let K := L*C^2
  let Y := c₀.Y H i
  let R := c₀.R
  have hD (w : State) : 0 ≤ D w := Real.sqrt_nonneg _
  have hone (w z : State) : |N w z| ≤ K * D w * D z := by
    have he := N.le_opNorm₂ w z
    rw [Real.norm_eq_abs] at he
    calc
      _ ≤ ‖N‖ * ‖w‖ * ‖z‖ := he
      _ ≤ L * (C * D w) * (C * D z) := by
        apply mul_le_mul
        · exact mul_le_mul hNorm (hMetric w) (norm_nonneg w) hL
        · exact hMetric z
        · exact norm_nonneg _
        · exact mul_nonneg hL (mul_nonneg hC (hD w))
      _ = _ := by dsimp [K]; ring
  have hY : N Y Y ≤ K * (D Y)^2 := by
    calc
      _ ≤ |N Y Y| := le_abs_self _
      _ ≤ K * D Y * D Y := hone Y Y
      _ = _ := by ring
  have hYR : |N Y R + N R Y| ≤ 2*K*D Y*D R := by
    calc
      _ ≤ |N Y R| + |N R Y| := abs_add_le _ _
      _ ≤ K * D Y * D R + K * D R * D Y := add_le_add (hone Y R) (hone R Y)
      _ = _ := by ring
  have hR : N R R ≤ -d*(D R)^2 := by
    have hS : N R R = g x * physicalNormalContribution q p R := by
      rw [physical_normal_bilinear q p R h]
      rfl
    exact hS.trans_le hSign
  have hu := normal_correction_upper N Y R (H.k i / c₀.J) K d (D Y) (D R)
    hd hY hYR hR
  change g x * physicalNormalContribution q p (Corrected.B c₀ H i) ≤ _
  rw [physical_normal_bilinear q p _ h]
  exact hu

end MHDFourCusp.MHD.PressureWord.Top
