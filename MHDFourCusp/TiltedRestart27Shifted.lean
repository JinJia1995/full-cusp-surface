import MHDFourCusp.TiltedRestart27Iterated

/-!
# Ten angular derivatives with the plane constants kept fixed

The top derivative of a constant offset is free. The strong bounds
are applied after subtracting the plane quantities, which need not
be bounded as the amplitude tends to zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Set Filter Topology
open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
theorem positive_order_shift (f : X → ℝ) (a b : ℝ) (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ (n+1) (fun y => a+f y-b) x‖ =
      ‖iteratedFDeriv ℝ (n+1) f x‖ := by
  have eq : fderiv ℝ (fun y => a+f y-b) = fderiv ℝ f := by
    funext y
    rw [fderiv_sub_const,fderiv_const_add]
  rw [← norm_iteratedFDeriv_fderiv,eq,norm_iteratedFDeriv_fderiv]

theorem shifted_limit (f : ℕ → X → ℝ) {a C : ℝ}
    (sm : ∀ i, ContDiff ℝ 11 (f i))
    (fee : ∀ i z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun y => f i y-a) z‖ ≤ C) :
    ContDiff ℝ 10 (value f) ∧
    (∀ z, Tendsto (fun i => f i z) along (𝓝 (value f z))) ∧
    ∀ z j, j ≤ 10 → ‖iteratedFDeriv ℝ j (fun y => value f y-a) z‖ ≤ C := by
  let g := fun i y => f i y-a
  obtain ⟨reg,conv⟩ := iterated_limit 10 g (C := C)
    (fun i => (sm i).sub contDiff_const) fee
  have lim (x : X) : Tendsto (fun i => f i x) along (𝓝 (value f x)) := by
    apply bounded f x (C := C+‖a‖)
    refine Eventually.of_forall fun i => ?_
    have hx : ‖f i x-a‖ ≤ C := by
      simpa only [norm_iteratedFDeriv_zero] using fee i x 0 (by decide)
    exact (congrArg norm (sub_add_cancel (f i x) a).symm).trans_le
      ((norm_add_le _ _).trans (add_le_add hx le_rfl))
  have offset : (fun x => value f x-a) = value g :=
    funext fun x => ((lim x).sub_const a).limUnder_eq.symm
  constructor
  · have eq : value f = fun x => value g x+a := by
      rw [← offset]
      exact funext fun x => (sub_add_cancel (value f x) a).symm
    rw [eq]
    exact reg.add contDiff_const
  refine ⟨lim,?_⟩
  rw [offset]
  exact fun z j hj => (conv z j hj).2

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.shifted_limit
