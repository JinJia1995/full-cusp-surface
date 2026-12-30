import MHDFourCusp.GeneralEntranceExtrapolate

/-!
# The affine intercept in the true coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryIntercept) "Σ₁" => Sample c i B J N k n

theorem velocity_label (s : Σ₁) :
    step normalIndex s.baseSpeed s.target =
      (s.divisor s.raw)⁻¹ * Mixed.time (spacing s.ray) (s.u,s.a₀) := by
  have sm : ContDiffAt ℝ ∞ (eigenvalue i ∘ s.basic) s.raw :=
    (eigenvalue_smooth i (c.zone s.state_mem).1).comp (f := s.basic) s.raw s.basic_smooth
  have comm : step normalIndex (eigenvalue i ∘ s.basic) s.raw = step none s.gap s.raw := by
    exact (jet_congr s.velocity [normalIndex]).self_of_nhds.symm.trans
      (((PressureWord.swap s.position_local.self_of_nhds normalIndex none).self_of_nhds).trans
        (jet_congr s.axis_long [none]).self_of_nhds)
  have g : Mixed.Local (spacing s.ray) (planeProj s.raw) := s.local_ray.deriv (0,1)
  have eq : step none s.gap s.raw = Mixed.time (spacing s.ray) (s.u,s.a₀) := by
    refine (proj_step g none).self_of_nhds.trans ?_
    rw [Function.comp_apply,s.proj,planeProj_time]; rfl
  refine (s.returning_label sm).self_of_nhds.trans ?_
  rw [Function.comp_apply,s.return_at,comm,eq,smul_eq_mul]

theorem intercept (s : Σ₁) (hk : 2 ≤ k) (hn : 3 ≤ n) (hJ : 1 < J) :
    s.thickness s.target + (s.t-s.u)*step none s.thickness s.target =
    (s.divisor s.raw)⁻¹ * extrapolate s.t (spacing s.ray) (s.u,s.a₀) -
      (s.t-s.u)*step normalIndex s.slip s.target := by
  have hv : step normalIndex s.baseSpeed s.target =
      fderiv ℝ (eigenvalue i) (s.baseAt s.target) (step normalIndex s.baseAt s.target) :=
    DFunLike.congr_fun (fderiv_comp _
      ((eigenvalue_smooth i (c.zone s.baseAt_mem).1).differentiableAt (by simp))
      (s.baseAt_smooth.differentiableAt (by simp))) (Cartesian.e normalIndex)
  rw [s.thickness_time hk s.ready.inlet.order hn hJ,← hv,s.velocity_label,
    (s.density_eq hk).self_of_nhds,Function.comp_apply,s.return_at,density,gap,
    s.proj,extrapolate]
  ring

theorem inverse_cost (s : Σ₁) : |(s.divisor s.raw)⁻¹| ≤ 4*J := by
  rw [abs_of_pos (inv_pos.mpr s.divisor_pos),← one_div,div_le_iff₀ s.divisor_pos]
  have hj := zero_lt_one.trans s.ready.inlet.cost.one
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 4*J)).mp s.divisor_range.1

theorem intercept_bound (s : Σ₁) (hk : 2 ≤ k) (hn : 3 ≤ n) (hJ : 1 < J)
    (hl : s.l = 0) (hs : s.t-s.u ≤ s.ε) (small : 2*movement B J*s.ε^2 ≤ 1)
    {A : ℝ} (hA : |step normalIndex s.slip s.target| ≤ A*s.ε^2) :
    |s.thickness s.target + (s.t-s.u)*step none s.thickness s.target| ≤
      (4*J*centerCharge B J+A)*s.ε^2*(s.t-s.u) := by
  rw [s.intercept hk hn hJ]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos s.remaining]
  have hj := zero_lt_one.trans hJ
  refine (add_le_add (mul_le_mul s.inverse_cost (s.old_taylor hl hs small)
    (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hA s.remaining.le)).trans_eq ?_
  ring

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.velocity_label
#print axioms MHDFourCusp.MHD.General.Entry.Sample.intercept
#print axioms MHDFourCusp.MHD.General.Entry.Sample.inverse_cost
#print axioms MHDFourCusp.MHD.General.Entry.Sample.intercept_bound
