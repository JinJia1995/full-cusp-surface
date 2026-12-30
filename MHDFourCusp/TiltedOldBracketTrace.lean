import MHDFourCusp.TiltedVectorDatum

/-! Transfer pressure bracket data from the actual old field.
The bracket is strictly inside the region retaining the true datum;
this distance is needed at the two endpoints as well. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter
open Divergence (Field)
open scoped Topology

theorem pressure_cut_trace_germ
    (old : Field) (R : Space → ℝ) (g : Datum) (ell : State →L[ℝ] ℝ)
    (line : ℝ → Space) (c a x τ : ℝ)
    (hline : ContinuousAt line x) (hin : |line x 0-c| < a)
    (htrace : ∀ y, |y 0-c| ≤ a → g y = old (event (R y) y))
    (hclock : (fun z => R (line z)) =ᶠ[𝓝 x] fun _ => τ) :
    (fun z => ell (g (line z))) =ᶠ[𝓝 x] fun z => ell (old (event τ (line z))) := by
  have hlong : ContinuousAt (fun z => line z 0) x :=
    (continuous_apply (0 : Fin 3)).continuousAt.comp hline
  have h₁ : ∀ᶠ z in 𝓝 x, |line z 0-c| < a :=
    (hlong.sub continuousAt_const).abs.eventually_lt continuousAt_const hin
  filter_upwards [h₁,hclock] with z hz hc
  change R (line z) = τ at hc
  rw [htrace (line z) hz.le, hc]

/-- Initial `deriv` can be taken from the physical old pressure, not
the artificial exterior extension of the restart datum. -/
theorem pressure_cut_trace_deriv
    (old : Field) (R : Space → ℝ) (g : Datum) (ell : State →L[ℝ] ℝ)
    (line : ℝ → Space) (c a x τ : ℝ)
    (hline : ContinuousAt line x) (hin : |line x 0-c| < a)
    (htrace : ∀ y, |y 0-c| ≤ a → g y = old (event (R y) y))
    (hclock : (fun z => R (line z)) =ᶠ[𝓝 x] fun _ => τ) :
    deriv (fun z => ell (g (line z))) x =
      deriv (fun z => ell (old (event τ (line z)))) x :=
  (pressure_cut_trace_germ old R g ell line c a x τ hline hin htrace hclock).deriv_eq

/-- Equality on a nondegenerate closed bracket also gives equality
of ordinary derivatives at its endpoints, if both physical paths
are differentiable there. No larger open comparison interval is
required for the initial slope test. -/
theorem pressure_closed_bracket_deriv {f g : ℝ → ℝ} {l r x : ℝ}
    (hlr : l < r) (hx : x ∈ Icc l r) (he : EqOn f g (Icc l r))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x = deriv g x := by
  have hu := uniqueDiffOn_Icc hlr x hx
  rw [← hf.derivWithin hu, ← hg.derivWithin hu]
  exact derivWithin_congr he (he hx)

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.pressure_cut_trace_deriv


#print axioms MHDFourCusp.MHD.GraphVector.pressure_closed_bracket_deriv
