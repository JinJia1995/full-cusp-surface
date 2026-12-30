import MHDFourCusp.TiltedCellSignedMass
import MHDFourCusp.PressureTopWeight

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box Flux event totalDiv)
open StripNorm (topWords topPower)

def entranceCellTop (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (b : Box) (m : ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ α ∈ topWords Index N, m s ^ (2 * topPower 3 N none α) *
    b.mass (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t) s

/-- Absorb precisely the critical signed rate in the actual fixed-cut
top energy. Integrable remainder and regular collar flux stay on the
right; no comparison to a coarser native energy enters the critical
coefficient. The patch estimate (hdiv) is the remaining input. -/
theorem entranceCellTop_absorption
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (m : ℝ → ℝ) (N : ℕ) (s ν c₀ : ℝ) (R : Word → Point → ℝ)
    (hs : s ∈ Ico b.start b.stop)
    (hm : 0 < m s) (hderiv : HasDerivWithinAt m ν (Ici s) s)
    (hc : 0 < c₀) (hr : c₀ ≤ -ν) (hN : Large N 0 c₀)
    (hreg : ∀ α ∈ topWords Index N,
      b.RegularFlux (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g))
    (hpos : ∀ α ∈ topWords Index N, ∀ z ∈ Icc b.lo b.hi,
      0 ≤ affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t (event s z))
    (hR : ∀ α ∈ topWords Index N, b.Joint (R α))
    (hdiv : ∀ α ∈ topWords Index N, ∀ z ∈ Icc b.lo b.hi,
      let F := affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
      totalDiv F (event s z) ≤
        (2 * (1+1/20) * count α * (-ν / m s)) * F .t (event s z) + R α (event s z)) :
    ∃ W, HasDerivWithinAt (entranceCellTop q t d₀ g b m N) W (Ici s) s ∧
      W + (2*c₀/m s) * entranceCellTop q t d₀ g b m N s ≤
        ∑ α ∈ topWords Index N, m s ^ (2 * topPower 3 N none α) *
          (b.mass (R α) s + b.collar
            (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g) s) := by
  let F := fun α => affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
  let U := fun α => b.mass (F α .t)
  let U' := fun α => b.mass (totalDiv (F α)) s + b.collar (F α) s
  let σ := fun α => 2 * (1+1/20) * count α * (-ν / m s)
  let S := topWords Index N
  let β := topPower 3 N (none : Index)
  let w := fun α => m s ^ (2 * β α)
  let Q := fun α => b.mass (R α) s + b.collar (F α) s
  let C := ∑ α ∈ S, w α * Q α
  have hs' := Ico_subset_Icc_self hs
  have hw (α : Word) : 0 ≤ w α := Real.rpow_nonneg hm.le _
  have hU (α : Word) (hα : α ∈ S) : 0 ≤ U α s := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
    exact fun z hz => mul_nonneg (sq_nonneg _) (hpos α hα z hz)
  have hr' (α : Word) (hα : α ∈ S) : U' α ≤ σ α * U α s + Q α := by
    let hF := hreg α hα
    have h₁ := (hF.joint .t).const_mul (σ α)
    have h₂ := hR α hα
    have hb : b.mass (totalDiv (F α)) s ≤
        b.mass (fun x => σ α * F α .t x + R α x) s :=
      MeasureTheory.setIntegral_mono_on (hF.total.integrable hs') ((h₁.add h₂).integrable hs')
        measurableSet_Icc (fun z hz => mul_le_mul_of_nonneg_left (hdiv α hα z hz) (sq_nonneg _))
    rw [h₁.mass_add h₂ hs', b.mass_const_mul] at hb
    exact (add_le_add_right hb _).trans_eq (by rw [add_assoc])
  have hraw : (∑ α ∈ S, w α * U' α) ≤
      (∑ α ∈ S, (σ α + (0:ℝ)/m s) * (w α * U α s)) + C := by
    dsimp only [C]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα => ((mul_le_mul_of_nonneg_left (hr' α hα) (hw α))).trans_eq ?_
    ring
  obtain ⟨r,hDx,hrx⟩ := Differentiation.top_estimate S β count U U' hm hderiv
    (fun α hα => (hreg α hα).rate hs) hU hc (show 0 ≤ (0:ℝ) by norm_num) hr hraw
  let A := ∑ α ∈ S, (β α - (1 + 1/20)*count α - 0/(2*c₀)) * (w α * U α s)
  have hA : entranceCellTop q t d₀ g b m N s ≤ A :=
    Finset.sum_le_sum fun α hα => le_mul_of_one_le_left
      (mul_nonneg (hw α) (hU α hα)) (hN.2 α hα).le
  have hE : 0 ≤ entranceCellTop q t d₀ g b m N s :=
    Finset.sum_nonneg fun α hα => mul_nonneg (hw α) (hU α hα)
  have hl := mul_le_mul (div_le_div_of_nonneg_right hr hm.le) hA hE
    (div_nonneg (hc.le.trans hr) hm.le)
  change r ≤ -2 * (-ν / m s) * A + C at hrx
  refine ⟨r,hDx,?_⟩
  change r + (2*c₀/m s)*entranceCellTop q t d₀ g b m N s ≤ C
  rw [show 2*c₀/m s = 2*(c₀/m s) by ring, mul_assoc]
  rw [mul_assoc] at hrx
  linarith only [hrx, hl]

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceCellTop_absorption
