import MHDFourCusp.EntranceGradient

/-!
# The leading quadratic polynomial in the new pressure label

The exact error in the pressure reading is of order ε²⁷. We retain
it in the mixed product with the label. This gives one full power
of ε relative to the smallest time part of the gap.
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

def weight (i : Family) (ε h l : ℝ) := ε*i.k*h + (timingData i).curvature/2*l^2

def cost (i : Family) (L : ℝ) :=
  2*L + (timingData i).curvature/2 * (1 + (rowCost i)^2)

theorem cost_pos (i : Family) (hL : 0 < L) : 0 < cost i L := by
  have hc := (timingData i).curvature_pos
  unfold cost
  positivity

theorem square_error (h : Threshold ε ρ ζ) (hq : 28 ≤ q)
    (hs : s ∈ Times ε τ i) (hb : |b-l| ≤ rowCost i / ε * (ε^q/2)) :
    |b^2-l^2| ≤ (1+(rowCost i)^2)*ε*(ε*(τ i-s)+b^2) := by
  have he := h.positive
  have hr : 0 ≤ rowCost i := norm_nonneg _
  have ha : |b-l| ≤ rowCost i * ε^27/2 := by
    calc
      _ ≤ rowCost i / ε * (ε^28/2) := hb.trans (mul_le_mul_of_nonneg_left
        (by linarith only [pow_le_pow_of_le_one he.le h.small hq]) (by positivity))
      _ = _ := by field_simp; ring
  have ht : 3*ε^50/4 ≤ τ i-s := by linarith only [hs.2]
  have ht' : 0 ≤ τ i-s := (by positivity : 0 ≤ 3*ε^50/4).trans ht
  have hh : (b-l)^2 ≤ (rowCost i)^2 * ε^2 * (ε*(τ i-s))/2 := by
    have ha' : (b-l)^2 ≤ (rowCost i * ε^27/2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h₁ := mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ (rowCost i)^2 * ε^3)
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one he.le h.small (by decide : 53 ≤ 54)) (sq_nonneg (rowCost i))
    linarith only [ha',h₁,h₂,mul_nonneg (sq_nonneg (rowCost i)) (pow_pos he 53).le]
  have hδ : ε*(b-l)^2 ≤ (b-l)^2 := mul_le_of_le_one_left (sq_nonneg _) h.small
  apply le_of_mul_le_mul_left _ he
  rw [show ε * |b^2-l^2| = |ε * (b^2-l^2)| by rw [abs_mul, abs_of_pos he],abs_le]
  have hn : 0 ≤ ε^2*(ε*(τ i-s)) := by positivity
  have hm : 0 ≤ (rowCost i)^2*ε^2*b^2 := by positivity
  constructor <;> linarith only [hh,hδ,hn,hm,mul_nonneg he.le (sq_nonneg (b-l)),sq_nonneg (ε*b+(b-l)),
    sq_nonneg (ε*b-(b-l)),sq_nonneg (b-l)]

theorem relative (hg : PlaneGap ε 1 R ρ L U τ a x i w) (h : Threshold ε ρ ζ)
    (hq : 28 ≤ q) (hs : s ∈ Times ε τ i)
    (ht : s ∈ Ioo ((timingData i).time ε-1) (τ i)) (hb : |b| ≤ ρ)
    (hd : |b-l| ≤ rowCost i / ε * (ε^q/2)) :
    |w.J (s,b) - weight i ε (τ i-s) l| ≤
      cost i L * (|l|+ε)*(ε*(τ i-s)+b^2) := by
  have he := h.positive
  have hc := (timingData i).curvature_pos
  have hh : 0 ≤ ε*(τ i-s)+b^2 :=
    add_nonneg (mul_nonneg he.le (sub_nonneg.mpr ht.2.le)) (sq_nonneg _)
  have hp := hg.cost
  have ha := hg.toAccurate.expansion_relative (Ioo_subset_Ioc_self ht) (hb.trans_lt hg.size.2)
  have hs' := square_error h hq hs hd
  have hx : |b|+ε ≤ 2*(|l|+ε) := by
    have h₁ := abs_sub_le b l 0
    rw [sub_zero,sub_zero] at h₁
    have h₂ := hd.trans (h.error hq i)
    have h₃ := pow_le_of_le_one he.le h.small (by decide : (26:ℕ) ≠ 0)
    linarith only [h₁,h₂,h₃,abs_nonneg l,he]
  have hw : w.J (s,b) - weight i ε (τ i-s) l =
      (w.J (s,b) - weight i ε (τ i-s) b) + (timingData i).curvature/2*(b^2-l^2) := by
    unfold weight
    ring
  rw [hw]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (half_pos hc)]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hs' (half_pos hc).le)).trans ?_
  unfold cost
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hp.le) hh
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (half_pos hc).le
    (by positivity : 0 ≤ 1+(rowCost i)^2)) (abs_nonneg l)) hh
  linarith only [h₁,h₂]

end Leading
end MHDFourCusp.Terminal
end
