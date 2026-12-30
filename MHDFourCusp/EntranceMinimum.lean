import MHDFourCusp.EntranceTube

/-!
# Locating the actual pressure minimum

A minimum has no greater spacing than the zero label. The pressure
component of the vector estimate therefore bounds the error at the
two labels by the same comparison value of J. Subtraction cancels
the leading time term exactly.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


namespace Leading

def error (i : Family) (L ρ : ℝ) := Leading.constant i L ρ / |Pressure.slope i| * upper i

theorem error_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < error i L ρ :=
  mul_pos (div_pos (constant_pos i hL ρ) (abs_pos.mpr (slope_ne i))) (upper_pos i)

def width (i : Family) (L ρ : ℝ) :=
  1 + 3*error i L ρ / ((timingData i).curvature/2)

theorem width_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < width i L ρ := by
  have he := error_pos i hL ρ
  have hc := (timingData i).curvature_pos
  unfold width
  positivity

def shift (i : Family) (L ρ : ℝ) := error i L ρ * (width i L ρ + 2)

theorem shift_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < shift i L ρ :=
  mul_pos (error_pos i hL ρ) (add_pos (width_pos i hL ρ) two_pos)

theorem locate {H K c : ℝ} (he : 0 < ε) (hK : 0 < K) (hc : 0 < c) (ht : H ≤ 1)
    (hh : c*l^2 ≤ K*(|l|+2*ε)*(ε*H)) :
    |l| ≤ (1+3*K/c)*ε := by
  rcases le_total |l| ε with h|h
  · exact h.trans (le_mul_of_one_le_left he.le (le_add_of_nonneg_right (by positivity)))
  have hp := he.trans_le h
  have hx : c*|l|^2 ≤ 3*K*ε*|l| := by
    rw [sq_abs]
    exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he.le ht)
      (by positivity : 0 ≤ K*(|l|+2*ε))).trans
        (by linarith only [mul_le_mul_of_nonneg_right h (mul_pos hK he).le]))
  have h₁ : |l| ≤ 3*K/c*ε := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hx]
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he.le)

theorem read_pressure {J M : ℝ} {V : State} (he : 0 < ε) (hJ : 0 < J)
    (hV : J * V MHD.p = ε*Pressure.slope i)
    (hn : ‖M • V - ε • vector i‖ ≤ Leading.constant i L ρ * ε * (|l|+ε)) :
    |J-M| ≤ Leading.constant i L ρ / |Pressure.slope i| * (|l|+ε) * J := by
  have h₁ := (PiLp.norm_apply_le (M • V - ε • vector i) MHD.p).trans hn
  have hv : vector i MHD.p = Pressure.slope i := by
    change Pressure.slope i * column i rest MHD.p = _
    rw [column_p,rest_p,gamma]
    ring
  change ‖M * V MHD.p - ε * vector i MHD.p‖ ≤ _ at h₁
  rw [Real.norm_eq_abs,hv] at h₁
  have hh := mul_le_mul_of_nonneg_left h₁ hJ.le
  have eq : J*(M * V MHD.p - ε * Pressure.slope i) =
      (M-J)*(ε*Pressure.slope i) := by rw [← hV]; ring
  rw [← abs_of_pos hJ,← abs_mul,eq,abs_mul,abs_mul,abs_of_pos he,abs_of_pos hJ,abs_sub_comm] at hh
  have hs := abs_pos.mpr (slope_ne i)
  apply le_of_mul_le_mul_right _ (mul_pos he hs)
  exact hh.trans_eq (by field_simp; ring)

end Leading

namespace FourEntrances
open Leading
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem gap_error (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (hm : spacingLine (actualChart u w ρ t) s y l ≤ spacingLine (actualChart u w ρ t) s y 0) :
    |spacingLine (actualChart u w ρ t) s y l - Leading.weight i ε (τ i-s) l| ≤
      Leading.error i L ρ * (|l|+ε) * (ε*(τ i-s)) := by
  have he := h.time.pos
  have hh := mul_pos he (sub_pos.mpr (g.incoming _ (interior_subset hs)).2)
  have hj := (mul_pos (lower_pos i) (add_pos_of_pos_of_nonneg hh (sq_nonneg l))).trans_le
    (g.shape hg h.threshold h.gain hs hl y).1
  have hv := read_pressure he hj (V := fderiv ℝ u.sol
    ((actualChart u w ρ t).graph (event s l y)) db) (g.signed hs hl y) (h.profile g hg hs hl y)
  have h₀ := (g.shape hg h.threshold h.gain hs (l := 0)
    (by rw [abs_zero]; exact half_pos g.size.1) y).2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h₀
  have hp := constant_pos i hg.cost ρ
  exact hv.trans ((mul_le_mul_of_nonneg_left (hm.trans h₀)
    (by positivity : 0 ≤ Leading.constant i L ρ / |Pressure.slope i| * (|l|+ε))).trans_eq
      (by unfold Leading.error; ring))

theorem near_axis (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (hm : spacingLine (actualChart u w ρ t) s y l ≤ spacingLine (actualChart u w ρ t) s y 0) :
    |l| ≤ width i L ρ * ε ∧
    (timingData i).curvature/2*l^2 ≤ Leading.shift i L ρ * ε^2*(τ i-s) := by
  have ht := h.time.pos
  have hp := error_pos i hg.cost ρ
  have hh := mul_pos ht (sub_pos.mpr (g.incoming _ (interior_subset hs)).2)
  have hv := (abs_le.mp (h.gap_error g hg hs hl y hm)).1
  have hz := (abs_le.mp (h.gap_error g hg hs (l := 0)
    (by rw [abs_zero]; exact half_pos g.size.1) y le_rfl)).2
  rw [abs_zero] at hz
  unfold Leading.weight at hv hz
  have hd : (timingData i).curvature/2*l^2 ≤ Leading.error i L ρ*(|l|+2*ε)*(ε*(τ i-s)) := by
    linarith only [hv,hz,hm]
  have ha := locate ht hp (half_pos (timingData i).curvature_pos)
    (by linarith only [(show s ∈ Times ε τ i from interior_subset hs).1] : τ i-s ≤ 1) hd
  change |l| ≤ width i L ρ * ε at ha
  refine ⟨ha,hd.trans ?_⟩
  unfold Leading.shift
  linarith only [mul_le_mul_of_nonneg_right ha (mul_pos hp hh).le]

end FourEntrances
end MHDFourCusp.Terminal
end
