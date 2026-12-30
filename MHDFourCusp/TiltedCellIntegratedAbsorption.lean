import MHDFourCusp.TiltedCellDefectAbsorption

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box Flux event totalDiv)
open StripNorm (topWords topPower)

/-- The damping argument needs only the summed weighted fixed-cut
rate estimate. In particular the nonlinear and curl terms may be
estimated by an integrated pairing rather than a pointwise inequality.
The constants and the time density are those of the actual current. -/
theorem entranceCellTop_absorption_integrated
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (m : ℝ → ℝ) (N : ℕ) (s ν c₀ L : ℝ) (Q : ℝ)
    (hs : s ∈ Ico b.start b.stop)
    (hm : 0 < m s) (hderiv : HasDerivWithinAt m ν (Ici s) s)
    (hc : 0 < c₀) (hr : c₀ ≤ -ν) (hL : 0 ≤ L) (hN : Large N L c₀)
    (hreg : ∀ α ∈ topWords Index N,
      b.RegularFlux (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g))
    (hpos : ∀ α ∈ topWords Index N, ∀ z ∈ Icc b.lo b.hi,
      0 ≤ affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t (event s z))
    (hIntegral :
      let F := fun α => affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
      let w := fun α => m s ^ (2 * topPower 3 N none α)
      (∑ α ∈ topWords Index N, w α * (b.mass (totalDiv (F α)) s + b.collar (F α) s)) ≤
      (∑ α ∈ topWords Index N,
        (2 * (1+1/20) * count α * (-ν / m s) + L/m s) *
          (w α * b.mass (F α .t) s)) + Q) :
    ∃ W, HasDerivWithinAt (entranceCellTop q t d₀ g b m N) W (Ici s) s ∧
      W + (2*c₀/m s) * entranceCellTop q t d₀ g b m N s ≤ Q := by
  let F := fun α => affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
  let U := fun α => b.mass (F α .t)
  let U' := fun α => b.mass (totalDiv (F α)) s + b.collar (F α) s
  let σ := fun α => 2 * (1+1/20) * count α * (-ν / m s) + L/m s
  let S := topWords Index N
  let β := topPower 3 N (none : Index)
  let w := fun α => m s ^ (2 * β α)
  have hw (α : Word) : 0 ≤ w α := Real.rpow_nonneg hm.le _
  have hU (α : Word) (hα : α ∈ S) : 0 ≤ U α s := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
    exact fun z hz => mul_nonneg (sq_nonneg _) (hpos α hα z hz)
  obtain ⟨r,hDx,hrx⟩ := Differentiation.top_estimate S β count U U' hm hderiv
    (fun α hα => (hreg α hα).rate hs) hU hc hL hr hIntegral
  let A := ∑ α ∈ S, (β α - (1 + 1/20)*count α - L/(2*c₀)) * (w α * U α s)
  have hA : entranceCellTop q t d₀ g b m N s ≤ A :=
    Finset.sum_le_sum fun α hα => le_mul_of_one_le_left
      (mul_nonneg (hw α) (hU α hα)) (hN.2 α hα).le
  have hE : 0 ≤ entranceCellTop q t d₀ g b m N s :=
    Finset.sum_nonneg fun α hα => mul_nonneg (hw α) (hU α hα)
  have hl := mul_le_mul (div_le_div_of_nonneg_right hr hm.le) hA hE
    (div_nonneg (hc.le.trans hr) hm.le)
  change r ≤ -2 * (-ν / m s) * A + Q at hrx
  refine ⟨r,hDx,?_⟩
  change r + (2*c₀/m s)*entranceCellTop q t d₀ g b m N s ≤ Q
  rw [show 2*c₀/m s = 2*(c₀/m s) by ring, mul_assoc]
  rw [mul_assoc] at hrx
  linarith only [hrx, hl]

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceCellTop_absorption_integrated
