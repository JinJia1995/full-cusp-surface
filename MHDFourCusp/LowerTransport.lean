import MHDFourCusp.LowerScalar

/-!
# Paying the transverse derivative at the lower orders

The spatial shift increases the exponent by at most nine tenths. In
the complete commutator the additional loss is only three tenths. We
retain the spacing in front of both products.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (w positive lower raw)
open Recovery.Product (power Data density size scale Coefficients LowerUniform)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ : ℝ}

open Recovery.Product (degree rowCost lower_pos power_eq cons_degree)

def ρ (m : ℝ) := m ^ (-(9:ℝ)/10)
def weight (m : ℝ) (α : Word) := m ^ power α
def jetNorm (q : Chart) (x : Point) (α : Word) := ‖jet α (state q) x‖
def errNorm (q : Chart) (x : Point) (α : Word) :=
  ‖error α (operator q.e) (forcing q.e) (state q) x‖
def nextNorm (q : Chart) (x : Point) (α : Word) :=
  ∑ i : Fin 2, ‖jet (sideIndex i :: α) (state q) x‖

theorem rho_one (hm : 0 < m) (hu : m ≤ 1) : 1 ≤ ρ m := by
  simpa only [ρ,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hm hu
    (show -(9:ℝ)/10 ≤ 0 by norm_num)

theorem weight_nonneg (hm : 0 < m) (α : Word) : 0 ≤ weight m α :=
  (Real.rpow_pos_of_pos hm _).le

theorem square (hm : 0 < m) (α : Word) : (weight m α)^2 = m ^ (2 * power α) :=
  Recovery.Product.sq_weight hm.le _

theorem step_loss (α : Word) (i : Fin 2) :
    power (sideIndex i :: α) ≤ power α + 9/10 := by
  rw [power_eq,power_eq,cons_degree,if_neg (show sideIndex i ≠ none from Option.some_ne_none _)]
  have h₀ := le_max_left (0:ℝ) (degree α - 96/5)
  have h₁ := le_max_right (0:ℝ) (degree α - 96/5)
  exact max_le (by linarith) (by linarith)

variable (d : Data q N m U x)
include d

theorem next_word (ha : α ∈ lower N) (i : Fin 2) :
    weight m α * √(q.J x) * jetNorm q x (sideIndex i :: α) ≤ ρ m * size q N m x := by
  have hl : (sideIndex i :: α).length ≤ N := Hierarchy.below ha
  have h₁ := d.state_jet (α := sideIndex i :: α) (by simp) hl
  have hw : m ^ power α ≤ ρ m * m ^ power (sideIndex i :: α) := by
    rw [ρ,← Real.rpow_add d.pos]
    exact Real.rpow_le_rpow_of_exponent_ge d.pos d.small (by linarith only [step_loss α i])
  rw [weight,jetNorm,mul_assoc]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (Real.rpow_pos_of_pos d.pos _).le

theorem next_sum (ha : α ∈ lower N) :
    weight m α * √(q.J x) * nextNorm q x α ≤ 2 * ρ m * size q N m x := by
  unfold nextNorm
  rw [Fin.sum_univ_two,mul_add,mul_assoc (2:ℝ),two_mul]
  exact add_le_add (next_word d ha 0) (next_word d ha 1)

theorem err_scale (p : Coefficients q N m P x) (ha : α ∈ lower N) :
    weight m α * √(q.J x) * errNorm q x α ≤ rowCost N U P * ρ m * size q N m x := by
  have he := d.complete_bound p (lower_pos ha) (Hierarchy.below ha).le
  rw [scale,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr d.smooth.valid.positive)] at he
  have hv : m ^ power α ≤ ρ m * m ^ (power α + 3/10) := by
    rw [ρ,← Real.rpow_add d.pos]
    exact Real.rpow_le_rpow_of_exponent_ge d.pos d.small (by linarith)
  unfold weight errNorm
  have hm := mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos d.pos (-(9:ℝ)/10)).le
  have ht := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (Real.sqrt_nonneg (q.J x))
      (norm_nonneg (error α (operator q.e) (forcing q.e) (state q) x)))
  unfold ρ at ht ⊢
  linarith only [hm,ht]

theorem regular (p : Coefficients q N m P x) (ha : α ∈ lower N) :
    (weight m α)^2 * (q.J x * jetNorm q x α *
      (jetNorm q x α + errNorm q x α + nextNorm q x α)) ≤
      (3 + rowCost N U P) * ρ m * density q N m x := by
  have h₁ := d.state_jet (lower_pos ha) (Hierarchy.below ha).le
  rw [← mul_assoc] at h₁
  rw [← d.size_sq]
  exact transverse d.smooth.valid.positive.le (weight_nonneg d.pos α)
    (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (rho_one d.pos d.small) (Real.sqrt_nonneg _) h₁ (err_scale d p ha) (next_sum d ha)

end MHDFourCusp.MHD.PressureWord.LowerTest
end
