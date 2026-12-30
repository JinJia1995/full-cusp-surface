import MHDFourCusp.TiltedLowerSpacingProduction
import MHDFourCusp.TiltedCellCurrent

/-! The spacing terms use the lower current on the actual entrance
word. Its longitudinal variable is compensated; its transverse
variables are the uncorrected Y columns. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart Axis HasD D dy db)
open PressureEnergy (Graph Col Dir)
open Divergence (dt)

def lowerSpacingMass (G : Graph) (W : Point → Col) (p : Point) : ℝ :=
  G.fields.mass p (G.Z W p) (G.Z W p) + G.squareY W p

def lowerSpacingSide (G : Graph) (W : Point → Col) (p : Point) (i : Axis) : ℝ :=
  G.fields.AD i p (G.Z W p) (G.Z W p) - G.d i p * G.squareY W p

def lowerTiltedMass (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) : ℝ :=
  lowerSpacingMass G W p - ∑ i, a i * lowerSpacingSide G W p i

def affineLowerCurrent (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) : PressureEnergy.Flux
  | .t => fun x => G.current W .t (affineClock t d₀ g x) -
      ∑ i : Axis, (t x * D (dy i) g x) * G.current W (.y i) (affineClock t d₀ g x)
  | .a => fun x => g x * G.current W .a (affineClock t d₀ g x)
  | .y i => fun x => g x * G.current W (.y i) (affineClock t d₀ g x)

theorem affineLowerCurrent_time (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let a := fun i : Axis => t x * D (dy i) g x
    affineLowerCurrent G W t d₀ g .t x = G.fields.J p * lowerTiltedMass G W p a := by
  intro p a
  change G.current W .t p - (∑ i : Axis, a i * G.current W (.y i) p) = _
  have hT : G.current W .t p = G.fields.J p * lowerSpacingMass G W p := by
    simp only [Graph.current,Graph.advector,PressureEnergy.Fields.quadratic,
      PressureEnergy.Fields.flux,ContinuousLinearMap.smul_apply,smul_eq_mul,lowerSpacingMass]
    ring
  have hY (i : Axis) : G.current W (.y i) p = G.fields.J p * lowerSpacingSide G W p i := by
    simp only [Graph.current,Graph.advector,PressureEnergy.Fields.quadratic,
      PressureEnergy.Fields.flux,ContinuousLinearMap.smul_apply,smul_eq_mul,lowerSpacingSide]
    ring
  rw [hT]
  simp_rw [hY,mul_left_comm (a _) (G.fields.J p)]
  rw [← Finset.mul_sum, lowerTiltedMass, mul_sub]

theorem lowerTiltedMass_coercive (G : Graph) (W : Point → Col)
    (p : Point) (a : Axis → ℝ)
    (hstate : G.fields.U p ∈ Ω)
    (hM : |G.fields.m p| * PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2)
    (hSpeed : ∀ i : Axis, |G.fields.U p (v i.succ)| + ConeSpeed.speed (G.fields.U p) ≤ 7/4)
    (hd : ∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ))
    (hSlope : ∑ i, |a i| ≤ (1/4 : ℝ)) :
    (1/16 : ℝ) * (G.fields.A p (G.Z W p) (G.Z W p) + G.squareY W p) ≤
      lowerTiltedMass G W p a := by
  have hZ := lower_spacing_tilted_mass_positive G.fields p a (G.Z W p) hstate hM hSpeed hSlope
  have hY : 0 ≤ G.squareY W p := by
    unfold Graph.squareY
    apply Finset.sum_nonneg
    intro i _
    exact ConeSpeed.metric_nonneg hstate _
  have hd' : -(7/4 : ℝ)*(∑ i, |a i|) ≤ ∑ i, a i * G.d i p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (a i))
    rw [← abs_mul] at hi
    linarith only [(abs_le.mp hi).1]
  have hCoef : (1/16 : ℝ) ≤ 1 + ∑ i, a i * G.d i p := by
    linarith only [hd',hSlope]
  have h := add_le_add hZ (mul_le_mul_of_nonneg_right hCoef hY)
  rw [mul_add]
  refine h.trans_eq ?_
  simp only [lowerTiltedMass,lowerSpacingMass,lowerSpacingSide,
    PressureEnergy.Fields.mass_apply,mul_sub,Finset.sum_sub_distrib,
    sub_sub_eq_add_sub,add_mul,Finset.sum_mul,one_mul,Fin.sum_univ_two]
  ring

/-- The explicit derivatives of J in the actual lower current, tested
on the entrance word. The time spacing derivative is paired with the
same mass that appears in the tilted flux. -/
theorem entrance_lower_spacing_from_current
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (htg : D dt g x = 0) (hbg : D db g x = 0)
    (hS : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    let a := fun i : Axis => t x * D (dy i) g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    g x * ((D dt q.J p + G.fields.σ p * D db q.J p) * lowerSpacingMass G W p +
      ∑ i, D (dy i) q.J p * lowerSpacingSide G W p i) =
      D dt J x * lowerTiltedMass G W p a +
      g x * (G.fields.σ p * D db J x * lowerSpacingMass G W p +
        ∑ i, D (dy i) J x * lowerSpacingSide G W p i) := by
  intro F p J a G W
  exact affine_spacing_production_joint q t d₀ g x (G.fields.σ p)
    (lowerSpacingMass G W p) (lowerSpacingSide G W p) ht hb hi hg htg hbg hS

/-- Pay the explicit spacing derivatives with the lower time current
itself. The contribution of the time derivative of spacing is
nonpositive, rather than an absolute-value loss of one inverse spacing. -/
theorem entrance_lower_spacing_paid
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν C : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (htg : D dt g x = 0) (hbg : D db g x = 0)
    (hS : Smooth q (affineClock t d₀ g x)) (hg₀ : 0 ≤ g x) (hC : 0 ≤ C) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    let a := fun i : Axis => t x * D (dy i) g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let σ := G.fields.σ p
    D dt J x ≤ 0 →
    |D db J x| ≤ C * Real.sqrt (q.J p) →
    (∀ i : Axis, |D (dy i) J x| ≤ C * Real.sqrt (q.J p)) →
    |G.fields.m p| * PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2 →
    (∀ i : Axis, |G.fields.U p (v i.succ)| + ConeSpeed.speed (G.fields.U p) ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    g x * ((D dt q.J p + σ * D db q.J p) * lowerSpacingMass G W p +
      ∑ i, D (dy i) q.J p * lowerSpacingSide G W p i) ≤
      (16 * g x * C * (2*|σ|+4) / Real.sqrt (q.J p)) *
        affineLowerCurrent G W t d₀ g .t x := by
  intro F p J a G W σ hT hJb hJy hM hSpeed hd hSlope
  let z := G.Z W p
  let Y := G.squareY W p
  let A := G.fields.A p z z
  let T := lowerTiltedMass G W p a
  have hstate : G.fields.U p ∈ Ω := hS.valid.ambient
  have hA : 0 ≤ A := ConeSpeed.metric_nonneg hstate z
  have hY : 0 ≤ Y := by
    dsimp [Y,Graph.squareY]
    apply Finset.sum_nonneg
    intro i _
    exact ConeSpeed.metric_nonneg hstate _
  have hCoerc : (1/16 : ℝ)*(A+Y) ≤ T :=
    lowerTiltedMass_coercive G W p a hstate hM hSpeed hd hSlope
  have hT₀ : 0 ≤ T := (mul_nonneg (by norm_num) (add_nonneg hA hY)).trans hCoerc
  have hmass : |lowerSpacingMass G W p| ≤ 2*(A+Y) := by
    obtain ⟨hl,hu⟩ := PressureEnergy.coercive hstate hM z
    have hC : G.fields.mass p z z = G.fields.A p (G.fields.test p z) z :=
      G.fields.mass_apply p z z
    have hl' : (1/2 : ℝ)*A ≤ G.fields.mass p z z := by
      rw [hC]
      change _ ≤ metric (G.fields.U p) (G.fields.test p z) z
      rw [metric_comm]
      exact hl
    have hu' : G.fields.mass p z z ≤ (3/2 : ℝ)*A := by
      rw [hC]
      change metric (G.fields.U p) (G.fields.test p z) z ≤ _
      rw [metric_comm]
      exact hu
    change |G.fields.mass p z z+Y| ≤ _
    rw [abs_of_nonneg (add_nonneg ((mul_nonneg (by norm_num) hA).trans hl') hY)]
    linarith only [hu',hA,hY]
  have hside (i : Axis) : |lowerSpacingSide G W p i| ≤ 2*(A+Y) := by
    have hAD : |G.fields.AD i p z z| ≤ (7/4 : ℝ)*A :=
      (ConeSpeed.symbol_bound i.succ hstate z).trans (mul_le_mul_of_nonneg_right (hSpeed i) hA)
    have hiY : |G.d i p * Y| ≤ (7/4 : ℝ)*Y := by
      rw [abs_mul,abs_of_nonneg hY]
      exact mul_le_mul_of_nonneg_right (hd i) hY
    change |G.fields.AD i p z z-G.d i p*Y| ≤ _
    linarith only [abs_sub (G.fields.AD i p z z) (G.d i p*Y),hAD,hiY,hA,hY]
  have hall : |σ*lowerSpacingMass G W p| + ∑ i, |lowerSpacingSide G W p i| ≤
      (2*|σ|+4)*(A+Y) := by
    rw [abs_mul,Fin.sum_univ_two]
    have h := mul_le_mul_of_nonneg_left hmass (abs_nonneg σ)
    calc
      _ ≤ |σ| *(2*(A+Y)) + (2*(A+Y)+2*(A+Y)) :=
        add_le_add h (add_le_add (hside 0) (hside 1))
      _ = _ := by ring
  have hbound := affine_spacing_production_half_power q t d₀ g x σ
    (lowerSpacingMass G W p) C (lowerSpacingSide G W p) ht hb hi hg htg hbg hS hg₀ hT
    hT₀ hJb hJy
  have hJ : 0 < q.J p := hS.valid.positive
  have hsq : Real.sqrt (q.J p) * Real.sqrt (q.J p) = q.J p := by
    rw [← pow_two,Real.sq_sqrt hJ.le]
  have hLive : affineLowerCurrent G W t d₀ g .t x = q.J p * T :=
    affineLowerCurrent_time G W t d₀ g x
  rw [hLive]
  calc
    _ ≤ _ := hbound
    _ ≤ g x * (C * Real.sqrt (q.J p)) * ((2*|σ|+4)*(A+Y)) :=
      mul_le_mul_of_nonneg_left hall (by positivity)
    _ ≤ g x * (C * Real.sqrt (q.J p)) * ((2*|σ|+4)*(16*T)) := by
      have h : A+Y ≤ 16*T := by linarith only [hCoerc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = (16*g x*C*(2*|σ|+4)) * (q.J p / Real.sqrt (q.J p)) * T := by
      rw [(div_eq_iff (Real.sqrt_pos.mpr hJ).ne').mpr hsq.symm]
      ring
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Top
