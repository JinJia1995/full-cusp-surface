import MHDFourCusp.LowerMatrixPeriodic

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Set

theorem periodic_slope_above_cut_min {f v k : ℝ → ℝ} {p a B m : ℝ}
    (hp : 0 < p) (hB : 0 < B)
    (hf : Function.Periodic f p) (hv : Function.Periodic v p)
    (hk : Function.Periodic k p) (hj : ∀ x ∈ Icc a (a+p), m ≤ f x)
    (hd : ∀ x ∈ Icc a (a+p), HasDerivAt f (v x) x)
    (hd' : ∀ x ∈ Icc a (a+p), HasDerivAt v (k x) x)
    (hc : ∀ x ∈ Icc a (a+p), k x ≤ B) :
    |v 0| ≤ Real.sqrt (2*B) * Real.sqrt (f 0-m) := by
  have hper : Function.Periodic (fun x => f x - m) p := by
    intro x
    change f (x + p) - m = f x - m
    rw [hf x]
  exact LowerMatrix.line_gradient hp hB hper hv hk
    (fun x hx => sub_nonneg.2 (hj x hx)) (fun x hx => (hd x hx).sub_const m) hd' hc

end MHDFourCusp.MHD.PressureWord.Recovery.Product
