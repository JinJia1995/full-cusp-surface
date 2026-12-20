import FriedrichsSmoothingCylinder
import Mathlib.MeasureTheory.Function.LpSpace.Basic

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
abbrev L2Cylinder (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)] (E : Type) [NormedAddCommGroup E] : Type :=
  ↥(Lp E 2 (volume : Measure (Cylinder3 p q)))

def kernelCell (p q : ℝ) : Set (Point 2) := coordinates3 ⁻¹' centeredDispCell p q

variable (k : Point 2 → ℝ)
    (hk : Measurable k) (hk1 : (∫⁻ z, ‖k z‖ₑ) < ⊤)
    (hk2 : MemLp k 2 (volume.restrict (kernelCell p q)))
    (hks : ∀ z ∉ kernelCell p q, k z = 0)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hk2 in
theorem kernel_cell_integrable (v : L2Cylinder p q E) (x : Cylinder3 p q) :
    IntegrableOn (fun z => k z • v (x - cover3 z)) (kernelCell p q) := by
  have hs := (Lp.memLp v).comp_measurePreserving (covered_shift_preserves x)
  letI : ENNReal.HolderTriple 2 2 1 := ⟨by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), inv_one]⟩
  exact memLp_one_iff_integrable.mp (hs.smul hk2)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hks in
theorem coveredKernel_congr (v w : Cylinder3 p q → E) (hvw : v =ᵐ[volume] w)
    (x : Cylinder3 p q) : coveredKernel k v x = coveredKernel k w x := by
  simp only [coveredKernel]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := kernelCell p q) (fun z hz => show k z • v (x - cover3 z) = 0 by rw [hks z hz, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := kernelCell p q) (fun z hz => show k z • w (x - cover3 z) = 0 by rw [hks z hz, zero_smul])]
  apply integral_congr_ae
  filter_upwards [(covered_shift_preserves x).quasiMeasurePreserving.ae hvw] with z hz
  exact congrArg (k z • ·) hz

def kernelLpMap : L2Cylinder p q E →ₗ[ℝ] L2Cylinder p q E where
  toFun v := (coveredKernel_memLp k v hk hk1 (Lp.stronglyMeasurable v).measurable (Lp.memLp v)).toLp _
  map_add' v w := by
    have he : coveredKernel k (⇑(v+w)) = coveredKernel k (⇑v + ⇑w) := by
      funext x
      exact coveredKernel_congr k hks _ _ (Lp.coeFn_add v w) x
    have hsum : coveredKernel k (⇑v + ⇑w) = coveredKernel k v + coveredKernel k w := by
      funext x
      simp only [coveredKernel, Pi.add_apply, smul_add]
      have hv0 : ∀ z ∉ kernelCell p q, k z • v (x-cover3 z) = 0 :=
        fun z hz => by rw [hks z hz, zero_smul]
      have hw0 : ∀ z ∉ kernelCell p q, k z • w (x-cover3 z) = 0 :=
        fun z hz => by rw [hks z hz, zero_smul]
      have hsum0 : ∀ z ∉ kernelCell p q,
          k z • v (x-cover3 z) + k z • w (x-cover3 z) = 0 :=
        fun z hz => by rw [hv0 z hz, hw0 z hz, add_zero]
      calc
        _ = ∫ z in kernelCell p q, k z • v (x-cover3 z) + k z • w (x-cover3 z) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hsum0).symm
        _ = (∫ z in kernelCell p q, k z • v (x-cover3 z)) +
            (∫ z in kernelCell p q, k z • w (x-cover3 z)) :=
          integral_add (kernel_cell_integrable k hk2 v x) (kernel_cell_integrable k hk2 w x)
        _ = _ := by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv0,
          setIntegral_eq_integral_of_forall_compl_eq_zero hw0]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (he.trans hsum) x)
  map_smul' c v := by
    have he : coveredKernel k (⇑(c • v)) = coveredKernel k (c • ⇑v) := by
      funext x
      exact coveredKernel_congr k hks _ _ (Lp.coeFn_smul c v) x
    have hs : coveredKernel k (c • ⇑v) = c • coveredKernel k v := by
      funext x
      simp only [coveredKernel, Pi.smul_apply, smul_comm (k _) c, integral_smul]
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (he.trans hs) x)

theorem kernelLpMap_bound (v : L2Cylinder p q E) :
    ‖kernelLpMap k hk hk1 hk2 hks v‖ ≤ (∫⁻ z, ‖k z‖ₑ).toReal * ‖v‖ := by
  change ‖(coveredKernel_memLp k v hk hk1 (Lp.stronglyMeasurable v).measurable (Lp.memLp v)).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top hk1 (Lp.eLpNorm_lt_top v)).ne
    (coveredKernel_eLpNorm_le k v hk hk1 (Lp.stronglyMeasurable v).measurable)

def kernelLpCLM : L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  (kernelLpMap k hk hk1 hk2 hks).mkContinuous _ (kernelLpMap_bound k hk hk1 hk2 hks)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.kernelLpCLM
