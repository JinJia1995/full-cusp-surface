import MHDFourCusp.PressureAccumulationCombined
import MHDFourCusp.Family

/-!
# Size of the amplification on the entrance interval

We use the initial minimum only. No negative power of the terminal
minimum occurs. The three gains are kept separate because their
coefficients can have different dependence on the amplitude.
-/
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set
open Closing (combinedPotential)

variable {ε κ R G G₉ G₄ G₁ s r : ℝ}

theorem potential_window {β : ℝ} (j : ℕ)
    (hβ : β < 1) (hj : (50:ℝ) * (1-β) = (j:ℝ)+1)
    (he : 0 < ε) (hk : 0 < κ) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hr : 0 ≤ r) (hr₁ : r ≤ R * ε^50) :
    Time.potential β G (κ*ε) r ≤ G / (κ * (1-β)) * R^(1-β) * ε^j := by
  have hn := sub_pos.mpr hβ
  have heq : (ε^50) ^ (1-β) = ε^j * ε := by
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
    change ε ^ ((50:ℝ) * (1-β)) = _
    rw [hj,Real.rpow_add he,Real.rpow_natCast,Real.rpow_one]
  have hh := Real.rpow_le_rpow hr hr₁ hn.le
  rw [Real.mul_rpow hR (pow_nonneg he.le _),heq] at hh
  unfold Time.potential
  refine (mul_le_mul_of_nonneg_left hh (div_nonneg hG
    (mul_nonneg (mul_nonneg hk.le he.le) hn.le))).trans_eq ?_
  field_simp
  ring

def exponentBound (κ R ε G₉ G₄ G₁ : ℝ) : ℝ :=
  10*G₉/κ * R^((1:ℝ)/10) * ε^4 + 5*G₄/κ * R^((1:ℝ)/5) * ε^9 +
    2*G₁/κ * R^((1:ℝ)/2) * ε^24

theorem exponent_bound (he : 0 < ε) (hk : 0 < κ) (hR : 0 ≤ R)
    (h₉ : 0 ≤ G₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁)
    (hr : 0 ≤ r) (hr₁ : r ≤ R * ε^50) :
    combinedPotential G₉ G₄ G₁ (κ*ε) r ≤ exponentBound κ R ε G₉ G₄ G₁ := by
  have u := potential_window (β:=9/10) 4 (by norm_num) (by norm_num) he hk hR h₉ hr hr₁
  have v := potential_window (β:=4/5) 9 (by norm_num) (by norm_num) he hk hR h₄ hr hr₁
  have w := potential_window (β:=1/2) 24 (by norm_num) (by norm_num) he hk hR h₁ hr hr₁
  refine (add_le_add (add_le_add u v) w).trans_eq ?_
  unfold exponentBound
  rw [show (1:ℝ)-9/10 = 1/10 by norm_num,show (1:ℝ)-4/5 = 1/5 by norm_num,
    show (1:ℝ)-1/2 = 1/2 by norm_num]
  ring

theorem small_exponent (κ R G₉ G₄ G₁ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε ≤ δ →
      exponentBound κ R ε G₉ G₄ G₁ ≤ Real.log 2 := by
  let f := fun e => exponentBound κ R e G₉ G₄ G₁
  have h : Continuous f := by unfold f exponentBound; fun_prop
  have hz : f 0 < Real.log 2 := by
    simpa [f,exponentBound] using Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt h continuous_const) 0 hz
  refine ⟨δ/2,by positivity,fun ε hε hε' => le_of_lt (hb ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hε]
  linarith

end MHDFourCusp.MHD.PressureWord.Top.Joint
