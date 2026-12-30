import MHDFourCusp.TiltedJointRegular

/-!
# The contribution of the value and the position

Only the geometric current has a spatial component. We split the time
derivative by the product rule on the same cut as the pressure rows.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology Set
open PressureEnergy (Dir totalDiv spaceDiv diagonal vec)
open PressureRows (Eigen D dy)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (k : Cut)

def value (α : Word) (x : Point) :=
  ‖(pulledStateJet k.q k.F α x).1‖^2 + (pulledPositionJet k.q k.F α x)^2

def valueWork (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive k.N, m ^ (2*power α) * |D dt (k.value α) x|

def geometryWork (m : ℝ) (x : Point) := work (Hierarchy.positive k.N) k.geomFlux m x

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}
namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem split_aux (hg : k.Germs x) (α : Word) :
    totalDiv (k.auxFlux α) x = D dt (k.value α) x + totalDiv (k.geomFlux α) x := by
  have hf : ContDiffAt ℝ ∞ k.F x := by
    have ht : ContDiffAt ℝ ∞ (fun y => k.t y) x := k.t.contDiff.contDiffAt
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((ht.mul (hg.lapse.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have hU : ContDiffAt ℝ 1 (fun y => (pulledStateJet k.q k.F α y).1) x :=
    ((jet_smooth h.point.smooth α).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).fst
  have hΦ : ContDiffAt ℝ 1 (pulledPositionJet k.q k.F α) x :=
    (jet_smooth (hg.smooth.graph.comp x hf) α).of_le (by simp)
  have hv : DifferentiableAt ℝ (k.value α) x :=
    ((ContDiffAt.norm_sq ℝ hU).add (hΦ.pow 2)).differentiableAt le_rfl
  have hsum : k.auxFlux α .t = k.value α + k.geomFlux α .t := rfl
  have hG : DifferentiableAt ℝ (k.geomFlux α .t) x := by
    have h₀ := (h.aux_C1 hg α .t).differentiableAt le_rfl
    rw [hsum] at h₀
    simpa only [Pi.add_apply,add_sub_cancel_left] using h₀.sub hv
  change D dt (k.auxFlux α .t) x + spaceDiv (k.geomFlux α) x =
    D dt (k.value α) x + (D dt (k.geomFlux α .t) x + spaceDiv (k.geomFlux α) x)
  rw [hsum,← add_assoc]
  exact congrArg (· + spaceDiv (k.geomFlux α) x)
    (((PressureRows.HasD.eval hv dt).add (PressureRows.HasD.eval hG dt)).value)

theorem aux_work (hg : k.Germs x) :
    work (Hierarchy.positive k.N) k.auxFlux m x ≤ k.valueWork m x + k.geometryWork m x := by
  unfold valueWork geometryWork work
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [h.split_aux hg α,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _)
    (Real.rpow_nonneg h.transport.weight.le _)) le_rfl

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.aux_work
