import FriedrichsPointwiseLipschitz

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def compactKernelEval (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (x : Cylinder3 p q) : L2Cylinder p q E →L[ℝ] E := by
  have hm : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    hk.memLp_of_hasCompactSupport hc
  have hz : ∀ z ∉ kernelCell p q, k z = 0 := fun z hz =>
    image_eq_zero_of_nmem_tsupport (fun h => hz (hs h))
  let L : L2Cylinder p q E →ₗ[ℝ] E :=
    { toFun := fun u => coveredKernel k u x
      map_add' := fun u v => by
        have he := coveredKernel_sub_lp k hm hz (u+v) v x
        rw [add_sub_cancel_right] at he
        exact eq_add_of_sub_eq he.symm
      map_smul' := fun c u => by
        have he := coveredKernel_congr k hz _ _ (Lp.coeFn_smul c u) x
        rw [he]
        simp only [coveredKernel, Pi.smul_apply, smul_comm (k _) c, integral_smul, RingHom.id_apply] }
  exact L.mkContinuous _ (fun u => compactKernel_pointwise_norm k hk hc hs u x)

@[simp] theorem compactKernelEval_apply (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (x : Cylinder3 p q) (u : L2Cylinder p q E) :
    compactKernelEval k hk hc hs x u = coveredKernel k u x := rfl

theorem compactKernelEval_norm_le (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (x : Cylinder3 p q) :
    ‖(compactKernelEval k hk hc hs x : L2Cylinder p q E →L[ℝ] E)‖ ≤
      (eLpNorm k 2 (volume.restrict (kernelCell p q))).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
  exact fun u => compactKernel_pointwise_norm k hk hc hs u x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compactKernelEval
#print axioms Cusp.LocalConstruction.compactKernelEval_norm_le
