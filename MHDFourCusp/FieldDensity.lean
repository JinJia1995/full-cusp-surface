import MHDFourCusp.FieldProducts

/-!
# The inverse density along a pressure-normalized column
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem Twice.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) :
    Twice (fun _ => a) 0 0 := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,?_⟩
  rw [deriv_const']
  exact hasDerivAt_const _ _

theorem Twice.affine (a b : ℝ) : Twice (fun t => a+t*b) b 0 := by
  have h (t : ℝ) : HasDerivAt (fun t => a+t*b) b t := by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add a
  exact ⟨Eventually.of_forall fun t => (h t).differentiableAt,h 0,
    (hasDerivAt_const _ _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (h t).deriv)⟩

theorem Twice.power (b r : ℝ) :
    Twice (fun t => (1+t*b)^r) (b*r) (b*r*(b*(r-1))) := by
  have pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t*b :=
    (show Continuous (fun t : ℝ => 1+t*b) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  have h (t : ℝ) (ht : 0 < 1+t*b) (u : ℝ) :
      HasDerivAt (fun t => (1+t*b)^u) (b*u*(1+t*b)^(u-1)) t := by
    have ha : HasDerivAt (fun t => 1+t*b) b t := by
      simpa using ((hasDerivAt_id' t).mul_const b).const_add 1
    exact ha.rpow_const (Or.inl ht.ne')
  refine ⟨pos.mono (fun t ht => (h t ht r).differentiableAt),?_,?_⟩
  · simpa using h 0 (by simp) r
  · have d : HasDerivAt (fun t => (1+t*b)^(r-1)) (b*(r-1)) 0 := by
      simpa using h 0 (by simp) (r-1)
    exact (d.const_mul (b*r)).congr_of_eventuallyEq
      (pos.mono fun t ht => (h t ht r).deriv)

theorem inverse_density :
    Twice (fun t => (1+t*gamma)^(-(3/5:ℝ))) (-1) (1+gamma) := by
  convert Twice.power gamma (-(3/5:ℝ)) using 1 <;> norm_num [gamma]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.const
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.affine
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.power
#print axioms MHDFourCusp.MHD.General.SingleBump.inverse_density
