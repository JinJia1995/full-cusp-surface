import MHDFourCusp.LowerMatrix
import LabelProfile

/-!
# Choice of the width and strength of the normal multiplier

The extra threshold Λ allows the same multiplier to absorb additional
terms elsewhere in the lower order equation. We choose the strength
first. The width is then decreased to make the undifferentiated
multiplier small compared with c, not just small compared with one.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


variable {G H κ Λ ν₀ Δ ε c η : ℝ}

structure Plan (G L H κ Λ ν₀ Δ : ℝ) : Prop where
  compression : 0 < κ
  strength : 0 < ν₀
  width : 0 < Δ
  central : max Λ (16*(H*G*L)^2) ≤ κ * ν₀
  small : 48 * H * L^3 * ν₀ * Δ ≤ κ
  tiny : ν₀ * Δ ≤ 1/48

theorem plan (G Λ : ℝ) (hL : 1 ≤ L) (hH : 1 ≤ H) (hκ : 0 < κ) :
    ∃ ν₀ Δ, Plan G L H κ Λ ν₀ Δ := by
  let A := max Λ (16*(H*G*L)^2)
  have hA : 0 ≤ A := (show 0 ≤ 16*(H*G*L)^2 by positivity).trans (le_max_right _ _)
  let V := (1+A)/κ
  have hV : 0 < V := by unfold V; positivity
  have hl := zero_lt_one.trans_le hL
  have hh := zero_lt_one.trans_le hH
  let B := 48 * H * L^3 * V
  have hB : 0 < B := by unfold B; positivity
  refine ⟨V,min (κ/B) ((1/48)/V),hκ,hV,by positivity,?_,?_,?_⟩
  · change A ≤ κ*((1+A)/κ)
    rw [mul_div_cancel₀ _ hκ.ne']
    exact le_add_of_nonneg_left zero_le_one
  · rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_left _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ hV).mp (min_le_right _ _)

/-- A bounded increasing primitive with unit derivative in the center. -/
structure Profile (cut : ℝ → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ 1 cut
  bound : ∀ x, |cut x| ≤ 2*δ
  lower : ∀ x, 0 ≤ deriv cut x
  upper : ∀ x, deriv cut x ≤ 1
  central : ∀ x, |x| ≤ δ → deriv cut x = 1

theorem profile {δ : ℝ} (hd : 0 < δ) : ∃ cut, Profile cut δ := by
  obtain ⟨f,hf,ha,hl,hu,hc⟩ := StripNorm.label_profile hd
  exact ⟨f,hf,ha,hl,hu,hc⟩

namespace Plan

variable (p : Plan G L H κ Λ ν₀ Δ) (he : 0 < ε)
include p he

theorem scale_small (hu : ε ≤ 1) : ν₀/ε * (Δ*ε^2) ≤ 1/48 := by
  have h : ν₀/ε * (Δ*ε^2) = ν₀*Δ*ε := by field_simp; ring
  rw [h]
  exact (mul_le_of_le_one_right (mul_pos p.strength p.width).le hu).trans p.tiny

theorem central_floor (hc : κ*ε ≤ c) : max Λ (16*(H*G*L)^2) ≤ c * (ν₀/ε) := by
  have hν := div_pos p.strength he
  refine p.central.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hν.le))
  exact le_of_eq (by field_simp; ring)

theorem central_small (hL : 1 ≤ L) (hH : 1 ≤ H) (hc : κ*ε ≤ c)
    (f : Profile cut (Δ*ε^2)) (x : ℝ) :
    24 * H * L^3 * |ν₀/ε * cut x| ≤ c := by
  rw [abs_mul,abs_of_pos (div_pos p.strength he)]
  have hl := zero_lt_one.trans_le hL
  have hh := zero_lt_one.trans_le hH
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (f.bound x) (div_pos p.strength he).le)
    (show 0 ≤ 24 * H * L^3 by positivity)).trans
      ((le_of_eq (by field_simp;ring)).trans ((mul_le_mul_of_nonneg_right p.small he.le).trans hc))

theorem tiny_m (hu : ε ≤ 1) (f : Profile cut (Δ*ε^2)) (x : ℝ) :
    |ν₀/ε * cut x| ≤ 1/2 := by
  rw [abs_mul,abs_of_pos (div_pos p.strength he)]
  refine (mul_le_mul_of_nonneg_left (f.bound x) (div_pos p.strength he).le).trans ?_
  linarith only [p.scale_small he hu]

theorem threshold (hL : 1 ≤ L) (hH : 1 ≤ H) (hc : κ*ε ≤ c)
    (f : Profile cut (Δ*ε^2)) {j x : ℝ} (hη : 0 < η)
    (hj : Δ*ε^2 < |x| → η*ε^4 ≤ j) :
    Threshold G L H c (η*ε^4) (ν₀/ε) (ν₀/ε * cut x) (ν₀/ε * deriv cut x) j ∧
      (Λ ≤ c * (ν₀/ε * deriv cut x) ∨ η*ε^4 ≤ j) := by
  have hv := div_pos p.strength he
  have ht : |ν₀/ε * deriv cut x| ≤ ν₀/ε := by
    rw [abs_of_nonneg (mul_nonneg hv.le (f.lower x))]
    exact mul_le_of_le_one_right hv.le (f.upper x)
  have ha : max Λ (16*(H*G*L)^2) ≤ c * (ν₀/ε * deriv cut x) ∨ η*ε^4 ≤ j := by
    rcases le_or_gt |x| (Δ*ε^2) with hl|hl
    · rw [f.central x hl,mul_one]
      exact Or.inl (p.central_floor he hc)
    exact Or.inr (hj hl)
  exact ⟨⟨by positivity,hv.le,ht,p.central_small he hL hH hc f x,
    ha.imp_left fun h => (le_max_right _ _).trans h⟩,
    ha.imp_left fun h => (le_max_left _ _).trans h⟩

end Plan

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
