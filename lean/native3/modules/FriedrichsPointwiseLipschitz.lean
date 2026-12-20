import FriedrichsActualKernels

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem coveredKernel_sub_lp (k : Point 2 → ℝ)
    (hk2 : MemLp k 2 (volume.restrict (kernelCell p q)))
    (hs : ∀ z ∉ kernelCell p q, k z = 0)
    (u v : L2Cylinder p q E) (x : Cylinder3 p q) :
    coveredKernel k (⇑(u-v)) x = coveredKernel k u x - coveredKernel k v x := by
  have he := coveredKernel_congr k hs _ _ (Lp.coeFn_sub u v) x
  rw [he]
  simp only [coveredKernel, Pi.sub_apply, smul_sub]
  have hu0 : ∀ z ∉ kernelCell p q, k z • u (x-cover3 z) = 0 :=
    fun z hz => by rw [hs z hz, zero_smul]
  have hv0 : ∀ z ∉ kernelCell p q, k z • v (x-cover3 z) = 0 :=
    fun z hz => by rw [hs z hz, zero_smul]
  have hsub0 : ∀ z ∉ kernelCell p q,
      k z • u (x-cover3 z) - k z • v (x-cover3 z) = 0 :=
    fun z hz => by rw [hu0 z hz, hv0 z hz, sub_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hu0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hv0]
  exact integral_sub (kernel_cell_integrable k hk2 u x) (kernel_cell_integrable k hk2 v x)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem compactKernel_pointwise_lipschitz (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (u v : L2Cylinder p q E) (x : Cylinder3 p q) :
    ‖coveredKernel k u x - coveredKernel k v x‖ ≤
      (eLpNorm k 2 (volume.restrict (kernelCell p q))).toReal * ‖u-v‖ := by
  have hmem : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    hk.memLp_of_hasCompactSupport hc
  rw [← coveredKernel_sub_lp k hmem
    (fun z hz => image_eq_zero_of_nmem_tsupport (fun hz' : z ∈ tsupport k => hz (hs hz'))) u v x]
  exact compactKernel_pointwise_norm k hk hc hs (u-v) x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compactKernel_pointwise_lipschitz
