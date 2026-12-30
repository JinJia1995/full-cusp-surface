import MHDFourCusp.PressureChart

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows

/-- Differentiate the two pullback chain rules on a common germ. The
identity d_s a = d_i g is essential; no lapse inverse is needed. -/
theorem fixed_clock_mixed {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x s i : E} {P W R : E → F} {g a : E → ℝ} {b : ℝ}
    (hP : ContDiffAt ℝ 2 P x)
    (hW : DifferentiableAt ℝ W x) (hR : DifferentiableAt ℝ R x)
    (hg : HasD x i g b) (ha : HasD x s a b)
    (hs : Filter.EventuallyEq (nhds x) (D s P) (fun z => g z • R z))
    (hi : Filter.EventuallyEq (nhds x) (D i P) (fun z => W z + a z • R z)) :
    D s W x = g x • D i R x - a x • D s R x := by
  have h₁ := ((HasD.mixed hP s i).congr hi).unique
    ((HasD.eval hW s).add (ha.smul (HasD.eval hR s)))
  have h₂ := ((HasD.mixed hP i s).congr hs).unique
    (hg.smul (HasD.eval hR i))
  have hc := HasD.commute hP s i
  rw [h₁,h₂] at hc
  calc
    D s W x = (D s W x + (b • R x + a x • D s R x)) -
        (b • R x + a x • D s R x) := by abel
    _ = g x • D i R x - a x • D s R x := by rw [hc]; abel

end MHDFourCusp.MHD.PressureRows
