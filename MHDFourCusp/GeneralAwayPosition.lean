import MHDFourCusp.GeneralAwayCurve

/-!
# From a small characteristic spacing to a short physical distance
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneFlow (Below Point)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w u y : ℝ} {φ : ℝ → State}
    {R G : ℝ → ℝ} {U : Profile} {a t x : Family → ℝ}
    {d : Family → Localization.Profile} {i : Family}

theorem PlaneResult.small_position (p : PlaneResult b φ ε ρ c d t a x l R G U)
    {F : ℝ} (he : 0 < ε) (hu : u ∈ Ico 0 (t i))
    (low : |(d i).a₀| ≤ c.D) (hB : 0 ≤ B) (hF : 0 < F)
    (width : c.C*ε+ε^8 ≤ c.A-c.D) (late : c.C*ε+F*ε^17 ≤ 1)
    (size : B*ε+2*F*ε^10 < 1)
    (hk : ε^2 ≤ (d i).curvature/4)
    (upper : ∀ z, |z| ≤ c.A → |spacing (X U i) (u,z)| ≤ B)
    (reserve : ε*(t i-u) ≤ F * spacing (X U i) (u,y))
    (short : |u-(d i).time ε| ≤ 1 → y ∈ Icc ((d i).a₀-c.r) ((d i).a₀+c.r))
    (tiny : spacing (X U i) (u,y) < ε^18) :
    |X U i (u,y)-x i| < ε^7 := by
  have dt : t i-u ≤ F*ε^17 := by
    apply le_of_mul_le_mul_left _ he
    exact reserve.trans ((mul_le_mul_of_nonneg_left tiny.le hF.le).trans_eq (by ring))
  have loc := (p.actual.face i).location
  have rest := abs_nonneg (x i-(d i).position ε)
  have hs : |u-(d i).time ε| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |t i-(d i).time ε| ≤ c.C*ε by
      linarith only [loc,rest,abs_nonneg (a i-(d i).a₀)])
    exact abs_le.mpr ⟨by linarith only [late,dt,h₁],by linarith only [late,dt,h₂,hu.2]⟩
  have side : |a i|+ε^8 ≤ c.A := by
    linarith only [width,low,loc,rest,abs_nonneg (t i-(d i).time ε),
      abs_sub_abs_le_abs_sub (a i) (d i).a₀]
  have shift := p.small_label he hu.2 hs (short hs) hk tiny
  have move := p.label_distance side hu shift upper
  have center := p.central_distance hu ((le_add_of_nonneg_right (pow_pos he 8).le).trans side)
  refine (abs_sub_le _ (X U i (u,a i)) _).trans_lt ?_
  calc
    _ ≤ B*ε^8 + 2*(F*ε^17) := add_le_add
      (move.trans (mul_le_mul_of_nonneg_left shift hB))
      (center.trans (mul_le_mul_of_nonneg_left dt (by norm_num)))
    _ = (B*ε+2*F*ε^10)*ε^7 := by ring
    _ < ε^7 := mul_lt_of_lt_one_left (pow_pos he _) size

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneResult.small_position
