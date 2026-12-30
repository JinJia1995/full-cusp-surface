import MHDFourCusp.PressureLabelSlope

/-!
# A Taylor step across the seam of a period

We first transfer both derivative identities to the periodic lift.
We then parametrize the whole descending segment by the unit
interval, allowing its signed length to be positive or negative.
Only an upper bound on the second derivative is used.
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


variable {f g k : ℝ → ℝ} {p a B : ℝ}

private theorem extend (hp : 0 < p) (hf : Function.Periodic f p) (hg : Function.Periodic g p)
    (hd : ∀ s ∈ Icc a (a+p), HasDerivAt f (g s) s) (s : ℝ) :
    HasDerivAt f (g s) s := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp s a
  have he := HasDerivAt.comp_sub_const s (n • p) (hd _ (Ico_subset_Icc_self hn))
  rw [(hg.zsmul n).sub_eq s,show (fun t => f (t-n • p)) = f from funext (hf.zsmul n).sub_eq] at he
  exact he

theorem line_gradient (hp : 0 < p) (hB : 0 < B)
    (hf : Function.Periodic f p) (hg : Function.Periodic g p) (hk : Function.Periodic k p)
    (hj : ∀ s ∈ Icc a (a+p), 0 ≤ f s)
    (hd : ∀ s ∈ Icc a (a+p), HasDerivAt f (g s) s)
    (hd' : ∀ s ∈ Icc a (a+p), HasDerivAt g (k s) s)
    (hc : ∀ s ∈ Icc a (a+p), k s ≤ B) :
    |g 0| ≤ Real.sqrt (2*B) * Real.sqrt (f 0) := by
  have hj' (s : ℝ) : 0 ≤ f s := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp s a
    rw [← (hf.zsmul n).sub_eq s]
    exact hj _ (Ico_subset_Icc_self hn)
  have hc' (s : ℝ) : k s ≤ B := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp s a
    rw [← (hk.zsmul n).sub_eq s]
    exact hc _ (Ico_subset_Icc_self hn)
  let v := -g 0/B
  have hv (t : ℝ) : HasDerivAt (fun y => y*v) v t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const v)
  have hu := SquareRoot.taylor_upper (f := fun t => f (t*v)) (g := fun t => g (t*v)*v)
    (k := fun t => k (t*v)*v*v) (M := B*v^2) zero_lt_one
    (fun t _ => (extend hp hf hg hd (t*v)).comp t (hv t))
    (fun t _ => ((extend hp hg hk hd' (t*v)).comp t (hv t)).mul_const v)
    (fun t _ => by dsimp only; rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right (hc' _) (sq_nonneg _))
  simp only [one_mul,zero_mul,one_pow,mul_one] at hu
  have he : f 0 + g 0*v + B*v^2/2 = (2*B*f 0-g 0^2)/(2*B) := by
    unfold v
    field_simp
    ring
  rw [he] at hu
  have hs := (le_div_iff₀ (by positivity : 0 < 2*B)).mp ((hj' v).trans hu)
  rw [zero_mul] at hs
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg (by positivity) (hj' _))).mpr
    ((sq_abs _).le.trans (sub_nonneg.mp hs))

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
