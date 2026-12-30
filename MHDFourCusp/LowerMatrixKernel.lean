import MHDFourCusp.Recovery

/-!
# Cancellation in the derivative of the normal flux

Write B = A M and denote the pressure-normalized polarization by R.
Since B R vanishes on a neighbourhood and B is symmetric at the
point, differentiating B(R,R) gives (∂B)(R,R) = 0. The conclusion
also holds for a nonextremal magnetosonic branch.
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


theorem kernel (h : Smooth q x) (j : PressureEnergy.Dir) :
    partialD j (graph q cut ν).fields.B x (Top.c q x).R (Top.c q x).R = 0 := by
  let f := (Top.base q).fields
  let r := fun y => (q.frame y).R
  have hr : DifferentiableAt ℝ r x := (h.valid.R_D 0).diff
  have hf : DifferentiableAt ℝ f.B x :=
    (h.frame.A.differentiableAt le_rfl).clm_comp (h.frame.M.differentiableAt le_rfl)
  have hs (z w : State) : f.B x z w = f.B x w z :=
    (PressureEnergy.normal_adj h.frame.state _ _).trans (metric_comm _ _ _)
  have he : ∀ᶠ y in 𝓝 x, f.M y (r y) = 0 :=
    (h.valid.args_D 0).diff.continuousAt.tendsto.eventually h.valid.eigen.eigen
  have hb : ∀ᶠ y in 𝓝 x, ∀ w, f.B y (r y) w = 0 := by
    filter_upwards [he] with y hy w
    change f.A y (f.M y (r y)) w = 0
    rw [hy,map_zero]
    rfl
  have hz : (fun s => f.B (line x j s) (r (line x j s)) (r (line x j s))) =ᶠ[𝓝 0]
      fun _ => (0:ℝ) := by
    have ht : Tendsto (line x j) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (line x j) by unfold line; fun_prop).continuousAt
        (x := (0:ℝ)) |>.tendsto
    exact (ht.eventually hb).mono (fun _ hs => hs _)
  have hm := LocalEnergy.slice_rule x (line x) j r f.B (PressureEnergy.line_zero _ _)
    (along_line hr _) (along_line (F := f.B) (E := Form State) hf j) hs
  rw [hb.self_of_nhds, mul_zero, zero_add] at hm
  exact hm.symm.trans (hz.deriv_eq.trans (deriv_const _ _))

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
