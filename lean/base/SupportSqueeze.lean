import AxialDilation
import SobolevMollifier

/-!
# Restoring the support interval after convolution

If the initial half-width is D₀, smoothing enlarges it by at most the
outer radius r of the bump. Evaluating the smooth function at a distance
multiplied by (D₀+r)/D₀ restores the original interval, including both
endpoints. This factor tends to one.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Strip
open scoped Topology
noncomputable section

variable {D₀ : ℝ}

def scale (n : ℕ) (hD : 0 < D₀) (i : ℕ) : ℝ :=
  1 + (smoothingBump n hD i).rOut / D₀

theorem scale_ge (n : ℕ) (hD : 0 < D₀) (i : ℕ) : 1 ≤ scale n hD i :=
  le_add_of_nonneg_right (div_pos (smoothingBump n hD i).rOut_pos hD).le

theorem scale_tendsto (n : ℕ) (hD : 0 < D₀) : Tendsto (scale n hD) atTop (𝓝 1) := by
  simpa only [zero_div,add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add ((radius_tends_to_zero n hD).div_const D₀)

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem squeeze_support (hD : 0 < D₀) (i : ℕ) {g : Point n → E} {P : ℝ}
    (out : ∀ᵐ x ∂volume, D₀ ≤ |x 0-P| → g x = 0)
    (x : Point n) (far : D₀ ≤ |x 0-P|) :
    mollify hD i g (axial P (scale n hD i) x) = 0 := by
  apply mollify_support hD i out
  have pos := zero_le_one.trans (scale_ge n hD i)
  rw [axial_zero,add_sub_cancel_left,abs_mul,abs_of_nonneg pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left far pos)
  rw [scale,add_mul,one_mul,div_mul_cancel₀ _ hD.ne']

end
end Cusp.Cartesian
