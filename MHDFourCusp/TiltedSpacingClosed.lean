import MHDFourCusp.TiltedSpacingHessian

/-!
# A square-root bound which needs no data beyond the two normal walls

If the derivative points outwards at the ends of a closed interval, the
quadratic descent step -v(0)/M stays in the interval. Taylor's upper
bound costs only one upper Hessian bound M, not a lower bound on J.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Set

private theorem descent {f v a : ℝ → ℝ} {ρ M : ℝ} (hr : 0 < ρ) (hM : 0 < M)
    (h₀ : 0 ≤ f 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, let x := t * (-(v 0)/M)
      HasDerivAt f (v x) x ∧ HasDerivAt v (a x) x ∧ a x ≤ M ∧ 0 ≤ f x) :
    |v 0| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (f 0) := by
  let d := -(v 0)/M
  have hf (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun w => f (w*d)) (v (t*d)*d) t := by
    simpa only [Function.comp_def,one_mul] using
      (h t ht).1.comp t ((hasDerivAt_id' t).mul_const d)
  have hv (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun w => v (w*d)*d) (a (t*d)*d*d) t := by
    simpa only [Function.comp_def,one_mul] using
      ((h t ht).2.1.comp t ((hasDerivAt_id' t).mul_const d)).mul_const d
  have cost (t) (ht : t ∈ Icc (0:ℝ) 1) : a (t*d)*d*d ≤ M*d^2 := by
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (h t ht).2.2.1 (sq_nonneg d)
  have endpt : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have pay : 0 ≤ f 0 + v 0*d + M*d^2/2 := by
    have tay := spacing_taylor_upper_on_segment hf hv cost endpt
    have pos : 0 ≤ f (1*d) := (h 1 endpt).2.2.2
    have b := pos.trans tay
    simpa only [zero_mul,mul_one,one_pow] using b
  have hd : M*d = -v 0 := mul_div_cancel₀ _ hM.ne'
  have sqv : (v 0)^2 ≤ 2*M*f 0 := by
    have e : 0 ≤ 2*M*(f 0 + v 0*d + M*d^2/2) :=
      mul_nonneg (mul_nonneg zero_le_two hM.le) pay
    rw [show 2*M*(f 0 + v 0*d + M*d^2/2) =
        2*M*f 0 + 2*v 0*(M*d) + (M*d)^2 by ring,hd] at e
    linarith only [e]
  have factor : 2*M ≤ ((1+ρ^2*M/2)/ρ)^2 := by
    rw [div_pow,le_div_iff₀ (pow_pos hr 2)]
    linarith only [sq_nonneg (1-ρ^2*M/2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt h₀]
  exact sqv.trans (mul_le_mul_of_nonneg_right factor h₀)

theorem sqrt_spacing_line {f v a : ℝ → ℝ} {ρ M : ℝ} (hr : 0 < ρ) (hM : 0 < M)
    (hf : ∀ t, HasDerivAt f (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (ha : ∀ t, a t ≤ M) (hn : ∀ t, 0 ≤ f t) :
    |v 0| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (f 0) :=
  descent (a := a) hr hM (hn 0) (fun _ _ => ⟨hf _,hv _,ha _,hn _⟩)

theorem sqrt_spacing_closed {f v a : ℝ → ℝ} {l r ρ M : ℝ} (hr : 0 < ρ) (hM : 0 < M)
    (center : (0:ℝ) ∈ Icc l r)
    (hf : ∀ t ∈ Icc l r, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc l r, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc l r, a t ≤ M) (hn : ∀ t ∈ Icc l r, 0 ≤ f t)
    (left : v l ≤ 0) (right : 0 ≤ v r) :
    |v 0| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (f 0) := by
  have dv (x) (hx : x ∈ Icc l r) :
      HasDerivAt (fun z => v z - M*z) (a x-M) x := by
    simpa using (hv x hx).sub ((hasDerivAt_id' x).const_mul M)
  have mono : AntitoneOn (fun z => v z - M*z) (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r)
    · exact fun x hx => (dv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(dv x (interior_subset hx)).deriv]
      exact sub_nonpos.mpr (ha x (interior_subset hx))
  have lr := center.1.trans center.2
  have room : -(v 0)/M ∈ Icc l r := by
    constructor
    · rw [le_div_iff₀ hM]
      have h := mono (left_mem_Icc.mpr lr) center center.1
      dsimp only at h
      linarith only [h,left]
    · rw [div_le_iff₀ hM]
      have h := mono center (right_mem_Icc.mpr lr) center.2
      dsimp only at h
      linarith only [h,right]
  apply descent (a := a) hr hM (hn 0 center)
  intro t ht x
  have mem : x ∈ Icc l r := by
    simpa [x,smul_eq_mul] using (convex_Icc l r) center room
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact ⟨hf _ mem,hv _ mem,ha _ mem,hn _ mem⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.sqrt_spacing_closed
