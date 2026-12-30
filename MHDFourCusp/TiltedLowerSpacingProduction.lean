import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.PressureMultiplier

/-! Isolate the spacing derivative before estimating a lower current.
The time term created by the tilted transverse derivative belongs to
the same tilted mass as the original time contribution. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart Axis HasD D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Retain the exact slope allowance in the comparison of the lower
time mass with the physical metric. -/
theorem lower_spacing_tilted_mass_bound
    (f : PressureEnergy.Fields) (p : Point) (a : Axis → ℝ) (z : State)
    (hstate : f.U p ∈ Ω)
    (hM : |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (hSpeed : ∀ i : Axis, |f.U p (v i.succ)| + ConeSpeed.speed (f.U p) ≤ 7/4) :
    ((1/2 : ℝ) - (7/4 : ℝ)*∑ i, |a i|)*f.A p z z ≤
      f.A p (f.test p z) z - ∑ i, a i * f.AD i p z z := by
  have hc : (1/2 : ℝ)*f.A p z z ≤ f.A p (f.test p z) z := by
    change _ ≤ metric (f.U p) (f.test p z) z
    rw [metric_comm]
    exact (PressureEnergy.coercive hstate hM z).1
  have hA : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hstate z
  have hAD (i : Axis) : |f.AD i p z z| ≤ (7/4 : ℝ)*f.A p z z :=
    (ConeSpeed.symbol_bound i.succ hstate z).trans (mul_le_mul_of_nonneg_right (hSpeed i) hA)
  have hSum : (∑ i, a i*f.AD i p z z) ≤ ((7/4 : ℝ)*∑ i, |a i|) * f.A p z z := by
    calc
      _ ≤ ∑ i, |a i| *((7/4 : ℝ)*f.A p z z) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ |a i * f.AD i p z z| := le_abs_self _
          _ = |a i| * |f.AD i p z z| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hAD i) (abs_nonneg _)
      _ = ((7/4 : ℝ)*∑ i, |a i|) * f.A p z z := by rw [← Finset.sum_mul]; ring
  linarith only [hc,hSum]

/-- A total slope of one quarter still leaves one sixteenth of the
physical metric in the tilted lower time mass. -/
theorem lower_spacing_tilted_mass_positive
    (f : PressureEnergy.Fields) (p : Point) (a : Axis → ℝ) (z : State)
    (hstate : f.U p ∈ Ω)
    (hM : |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (hSpeed : ∀ i : Axis, |f.U p (v i.succ)| + ConeSpeed.speed (f.U p) ≤ 7/4)
    (hSlope : ∑ i, |a i| ≤ (1/4 : ℝ)) :
    (1/16 : ℝ)*f.A p z z ≤
      f.A p (f.test p z) z - ∑ i, a i * f.AD i p z z := by
  have hA : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hstate z
  refine (mul_le_mul_of_nonneg_right ?_ hA).trans
    (lower_spacing_tilted_mass_bound f p a z hstate hM hSpeed)
  linarith only [hSlope]

/-- The scalar identity can be applied to the values of the actual
lower-current forms on the pulled columns. No inverse spacing or
inverse lapse enters it. -/
theorem affine_spacing_production_joint
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (σ A : ℝ) (B : Axis → ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (htg : D dt g x = 0) (hbg : D db g x = 0)
    (hS : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    g x * ((D dt q.J p + σ * D db q.J p) * A + ∑ i, D (dy i) q.J p * B i) =
      D dt J x * (A - ∑ i : Axis, (t x * D (dy i) g x) * B i) +
      g x * (σ * D db J x * A + ∑ i, D (dy i) J x * B i) := by
  intro F p J
  have hJ : DifferentiableAt ℝ q.J p :=
    hS.packed.snd.fst.fst.differentiableAt (by simp)
  have hF (a w : Point) (h : HasD x a (clockChange t dt g) w) : HasD x a F w := by
    change HasD x a (fun z => clockChange t dt g z+d₀) w
    exact (h.add (HasD.const x a d₀)).change (add_zero _)
  have hT : D dt J x = g x * D dt q.J p := by
    have h := ((HasD.eval hJ (g x • dt)).comp
      (hF dt _ (PressureRows.clockChange_time t dt g x hg ht htg))).value
    simpa only [J,D,map_smul,smul_eq_mul] using h
  have hB : D db J x = D db q.J p := by
    have h := PressureRows.clockChange_side t dt g x db hg hb
    have h' : HasD x db (clockChange t dt g) db :=
      h.change (by rw [hbg,mul_zero,zero_smul,add_zero])
    exact ((HasD.eval hJ db).comp (hF db db h')).value
  have hY (i : Axis) : D (dy i) J x =
      D (dy i) q.J p + (t x * D (dy i) g x) * D dt q.J p := by
    have h := ((HasD.eval hJ _).comp
      (hF (dy i) _ (PressureRows.clockChange_side t dt g x (dy i) hg (hi i)))).value
    simpa only [J,D,map_add,map_smul,smul_eq_mul] using h
  rw [hT,hB]
  simp_rw [hY,add_mul,Finset.sum_add_distrib]
  rw [mul_sub,Finset.mul_sum]
  simp only [Fin.sum_univ_two]
  ring

/-- On the positive tilted cut the dangerous time derivative has a
sign. The remaining spacing contribution spends only a half power
when the fixed-cut spatial derivatives satisfy the square-root bound. -/
theorem affine_spacing_production_half_power
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (σ A C : ℝ) (B : Axis → ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (htg : D dt g x = 0) (hbg : D db g x = 0)
    (hS : Smooth q (affineClock t d₀ g x)) (hg₀ : 0 ≤ g x) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    D dt J x ≤ 0 →
    0 ≤ A - ∑ i : Axis, (t x * D (dy i) g x) * B i →
    |D db J x| ≤ C * Real.sqrt (q.J p) →
    (∀ i : Axis, |D (dy i) J x| ≤ C * Real.sqrt (q.J p)) →
    g x * ((D dt q.J p + σ * D db q.J p) * A + ∑ i, D (dy i) q.J p * B i) ≤
      g x * (C * Real.sqrt (q.J p)) * (|σ * A| + ∑ i, |B i|) := by
  intro F p J hT hMass hA hY
  rw [affine_spacing_production_joint q t d₀ g x σ A B ht hb hi hg htg hbg hS]
  have hN : σ * D db J x * A ≤ (C * Real.sqrt (q.J p)) * |σ*A| := by
    calc
      _ ≤ |σ * D db J x * A| := le_abs_self _
      _ = |D db J x| * |σ*A| := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have hSide (i : Axis) : D (dy i) J x * B i ≤ (C * Real.sqrt (q.J p)) * |B i| := by
    calc
      _ ≤ |D (dy i) J x * B i| := le_abs_self _
      _ = |D (dy i) J x| * |B i| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hY i) (abs_nonneg _)
  have hJ := add_le_add hN (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hSide i))
  rw [← Finset.mul_sum,← mul_add] at hJ
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hT hMass)).trans
    ((mul_le_mul_of_nonneg_left hJ hg₀).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top
