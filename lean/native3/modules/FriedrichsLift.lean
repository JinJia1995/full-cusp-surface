import FriedrichsSigned
import FriedrichsDifferentiate
import FriedrichsRepoCell
import SobolevMollifier
import WeakConvolution

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ENNReal ContDiff

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

def cover3 (z : Point 2) : Cylinder3 p q :=
  (z 0, (z 1 : AddCircle p), (z 2 : AddCircle q))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem measurable_cover3 : Measurable (cover3 (p := p) (q := q)) :=
  (measurable_pi_apply _).prodMk
    ((AddCircle.measurable_mk'.comp (measurable_pi_apply _)).prodMk
      (AddCircle.measurable_mk'.comp (measurable_pi_apply _)))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem cover3_sub (x y : Point 2) :
    cover3 (p := p) (q := q) (x-y) = cover3 x - cover3 y := by
  simp [cover3, AddCircle.coe_sub]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def coveredKernel (k : Point 2 → ℝ) (v : Cylinder3 p q → E)
    (x : Cylinder3 p q) : E := ∫ y, k y • v (x - cover3 y)

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E] in
theorem coveredKernel_pullback (k : Point 2 → ℝ) (v : Cylinder3 p q → E) (x : Point 2) :
    coveredKernel k v (cover3 x) = ∫ y, k y • (v ∘ cover3) (x-y) := by
  simp only [coveredKernel, Function.comp_apply, cover3_sub]

theorem coveredKernel_eLpNorm_le (k : Point 2 → ℝ) (v : Cylinder3 p q → E)
    (hk : Measurable k) (hfin : (∫⁻ z, ‖k z‖ₑ) < ⊤) (hv : Measurable v) :
    eLpNorm (coveredKernel k v) 2 volume ≤ (∫⁻ z, ‖k z‖ₑ) * eLpNorm v 2 volume := by
  have hj : Measurable (fun a : Cylinder3 p q × Point 2 =>
      a.1 - cover3 a.2) := measurable_fst.sub (measurable_cover3.comp measurable_snd)
  exact signed_translate_young (fun z x => x - cover3 z) v k hk hfin
    (fun z => by simpa [sub_eq_add_neg] using cylinder3_translation (-(cover3 z)))
    (hv.comp hj).enorm hv.enorm

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E] in
theorem coveredMollifier_weakDerivative [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) (i : ℕ) (v w : Cylinder3 p q → E) (u : Point 2)
    (hv : LocallyIntegrable (v ∘ cover3) volume) (hw : LocallyIntegrable (w ∘ cover3) volume)
    (h : Cusp.Cartesian.WeakPartial (n := 2) (E := E) (v ∘ cover3) (w ∘ cover3) u) (x : Point 2) :
    fderiv ℝ (coveredKernel (Cusp.Cartesian.kernel hr i) v ∘ cover3) x u
      = coveredKernel (Cusp.Cartesian.kernel hr i) w (cover3 x) := by
  simp only [Function.comp_apply, coveredKernel_pullback]
  exact h.convolve hv hw _ (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed x

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coveredMollifier_weakDerivative

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Cartesian
open scoped ENNReal ContDiff

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coveredKernel_memLp (k : Point 2 → ℝ) (v : Cylinder3 p q → E)
    (hk : Measurable k) (hfin : (∫⁻ z, ‖k z‖ₑ) < ⊤) (hv : Measurable v)
    (hvp : MemLp v 2 volume) : MemLp (coveredKernel k v) 2 volume := by
  have hj : Measurable (fun a : Cylinder3 p q × Point 2 =>
      a.1 - cover3 a.2) := measurable_fst.sub (measurable_cover3.comp measurable_snd)
  exact signed_translate_memLp (fun z x => x - cover3 z) v k hk hfin
    (fun z => by simpa [sub_eq_add_neg] using cylinder3_translation (-(cover3 z)))
    (hv.comp hj).enorm hv.enorm hvp
    (((hk.comp measurable_snd).smul (hv.comp hj)).stronglyMeasurable)

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem coveredKernel_derivative (k : Point 2 → ℝ) (v : Cylinder3 p q → E)
    (hk : HasCompactSupport k) (hk' : ContDiff ℝ 1 k)
    (hv : LocallyIntegrable (v ∘ cover3) volume) (x u : Point 2) :
    fderiv ℝ (coveredKernel k v ∘ cover3) x u =
      coveredKernel (fun z => fderiv ℝ k z u) v (cover3 x) := by
  simp only [Function.comp_apply, coveredKernel_pullback]
  exact kernel_smul_convolution_fderiv k (v ∘ cover3) hk hk' hv x u

/-- The signed derivative kernel, restricted to the original repository
slice, obeys the same bound with no period-cell normalization factors. -/
theorem mollifier_derivative_repo_slice {R : ℝ} (hR : 0 < R) (period : Fin 2 → ℝ)
    (hp : ∀ j, 0 < period j) [Fact (0 < period 0)] [Fact (0 < period 1)]
    {r : ℝ} (hr : 0 < r) (i : ℕ) (u : Point 2)
    (v : Cylinder3 (period 0) (period 1) → E) (hv : Measurable v)
    (hpv : MemLp v 2 volume) :
    let k' := fun z => fderiv ℝ (kernel hr i) z u
    let m := cylinderVolume hR period hp
    eLpNorm (coveredKernel k' v ∘ repoCellToCylinder period) 2 m ≤
      (∫⁻ z, ‖k' z‖ₑ) * eLpNorm (v ∘ repoCellToCylinder period) 2 m := by
  dsimp only
  let φ := smoothingBump 2 hr i
  have hc : ContDiff ℝ ∞ (kernel hr i) := φ.contDiff_normed
  have hs : HasCompactSupport (kernel hr i) := φ.hasCompactSupport_normed
  have hcont : Continuous (fun z => fderiv ℝ (kernel hr i) z u) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hl1 := hcont.integrable_of_hasCompactSupport (μ := volume) (hs.fderiv_apply ℝ u)
  have hfin := hl1.2
  have hm := repo_cell_measurePreserving hR period hp
  have hout := coveredKernel_memLp _ v hcont.measurable hfin hv hpv
  rw [eLpNorm_comp_measurePreserving hout.aestronglyMeasurable hm,
    eLpNorm_comp_measurePreserving hpv.aestronglyMeasurable hm]
  exact coveredKernel_eLpNorm_le _ v hcont.measurable hfin hv

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.mollifier_derivative_repo_slice
