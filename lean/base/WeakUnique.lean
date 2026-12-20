import SobolevMollifier
import WeakConvolution

/-!
# Uniqueness of a weak directional derivative

Two almost everywhere equal representatives give the same integral
against every differentiated test. Test with a reflected translate of
each mollifier to identify the regularizations of their weak derivatives
at every point. Almost everywhere convergence then identifies the weak
derivatives themselves.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Strip
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem WeakPartial.unique {f g f' g' : Point n → E} {v : Point n}
    (w : WeakPartial f g v) (w' : WeakPartial f' g' v)
    (hf : f =ᵐ[volume] f') (hg : LocallyIntegrable g volume)
    (hg' : LocallyIntegrable g' volume) : g =ᵐ[volume] g' := by
  have same (ψ : Point n → ℝ) (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
      (∫ z, ψ z • g z) = ∫ z, ψ z • g' z := by
    have eq : (∫ z, fderiv ℝ ψ z v • f z) = ∫ z, fderiv ℝ ψ z v • f' z := by
      apply integral_congr_ae
      filter_upwards [hf] with z hz
      rw [hz]
    have left := w ψ hc hk
    rw [eq] at left
    exact add_right_cancel (left.trans (w' ψ hc hk).symm)
  have regular (i : ℕ) (x : Point n) :
      mollify zero_lt_one i g x = mollify zero_lt_one i g' x := by
    let φ : Point n → ℝ := kernel zero_lt_one i
    have hc : ContDiff ℝ ∞ φ := (smoothingBump n zero_lt_one i).contDiff_normed
    have hk : HasCompactSupport φ := (smoothingBump n zero_lt_one i).hasCompactSupport_normed
    have swap (u : Point n → E) :
        mollify zero_lt_one i u x = ∫ z, φ (x-z) • u z :=
      convolution_lsmul_swap (f := φ) (g := u) (μ := volume)
    rw [swap g,swap g']
    exact same _ (hc.comp (contDiff_const.sub contDiff_id))
      (hk.comp_homeomorph (Homeomorph.subLeft x))
  filter_upwards [mollify_ae zero_lt_one hg,mollify_ae zero_lt_one hg'] with x hx hx'
  exact tendsto_nhds_unique_of_eventuallyEq hx hx' (Eventually.of_forall fun i => regular i x)

end Cusp.Cartesian
