import MHDFourCusp.GeneralEntrancePrices

/-!
# A common interval of invertible pressure levels
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}


/-- The strip only uses past times. Its orientation is independent
of the sign of the genuine nonlinearity. -/
theorem EntranceBand.calibration (h : EntranceBand c i b ε w B t a x d R U N)
    (bg : Background R U b c.K) (hb : b ∈ fields) (hN : 1 ≤ N)
    (tip : Tip c i b ε a t d U z) (hB : 0 ≤ B)
    (hJ : |(pivot i b d)⁻¹| ≤ J) (hr : r ∈ Ioc 0 w)
    (small : gamma*(‖coord p‖*(B*ε)) ≤ 1)
    (center : B*ε^2*r*J ≤ r/8)
    (fee : (B*r+B*r+2*c.C*ε)*J + gamma*(‖coord p‖*(B*ε)) ≤ 1/2) :
    Pressure.Strip (calibrated i b ε d U z) (Ico (t-r) t) a r := by
  have hj := (abs_nonneg _).trans hJ
  have live (u) (hu : u ∈ Ico (t-r) t) : u ∈ Ico (t-w) t :=
    ⟨(sub_le_sub_left hr.2 t).trans hu.1,hu.2⟩
  refine ⟨hr.1,?_,?_⟩
  · intro u hu
    exact (h.center_price bg hN tip hJ (live u hu)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show t-u ≤ r by
        linarith only [hu.1]) (mul_nonneg hB (sq_nonneg _))) hj).trans center)
  intro u hu y hy
  have lab : |y-a| ≤ r := abs_le.mpr
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have good := h.slope_price bg hb hN tip hJ small (live u hu) (lab.trans hr.2)
  have bound := good.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left lab hB)
        (mul_le_mul_of_nonneg_left (show t-u ≤ r by linarith only [hu.1]) hB)) le_rfl) hj) le_rfl).trans fee)
  have smooth := rayPressure_smooth bg (h.strip u (live u hu) y (lab.trans hr.2)).2.2.1
  have diff := (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
  have fd : HasDerivAt (Pressure.fiber (calibrated i b ε d U z) u)
      (Commuted.L (rayPressure i U) (u,y)/(ε*pivot i b d)) y :=
    (diff.sub_const (z p)).div_const _
  rw [fd.deriv]
  linarith only [(abs_le.mp bound).1]

theorem strip_radius (c : PlaneBounds) (B J : ℝ) (hw : 0 < w) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) w ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), gamma*(‖coord p‖*(B*ε)) ≤ 1 ∧ B*ε^2*r*J ≤ r/8 ∧
    (B*r+B*r+2*c.C*ε)*J + gamma*(‖coord p‖*(B*ε)) ≤ 1/2 := by
  have hr : ∀ᶠ r in 𝓝 (0:ℝ), (B*r+B*r)*J < 1/2 :=
    (show ContinuousAt (fun x : ℝ => (B*x+B*x)*J) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hw,hr.filter_mono nhdsWithin_le_nhds] with r h fee
  refine ⟨⟨h.1,h.2.le⟩,?_⟩
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have first := (show ContinuousAt (fun x : ℝ => gamma*(‖coord p‖*(B*x))) 0 by fun_prop)
    |>.eventually_lt (continuousAt_const (y := (1:ℝ))) (by norm_num)
  have middle := (show ContinuousAt (fun x : ℝ => B*x^2*r*J) 0 by fun_prop)
    |>.eventually_lt (continuousAt_const (y := r/8)) (by simpa using div_pos h.1 (by norm_num : (0:ℝ)<8))
  have last := (show ContinuousAt (fun x : ℝ => (B*r+B*r+2*c.C*x)*J +
    gamma*(‖coord p‖*(B*x))) 0 by fun_prop)
    |>.eventually_lt (continuousAt_const (y := (1:ℝ)/2)) (by simpa using fee)
  filter_upwards [first,middle,last] with ε hf hm hl
  exact ⟨hf.le,hm.le,hl.le⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.EntranceBand.calibration
#print axioms MHDFourCusp.MHD.General.strip_radius
