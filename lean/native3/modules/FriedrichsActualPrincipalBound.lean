import FriedrichsPrincipalEnergy
import FriedrichsActualSourceValue

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff InnerProductSpace NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private theorem meas_descend {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Cylinder3 p q → Y) (h : Continuous (F ∘ cover3)) : Measurable F := by
  simpa only [Function.comp_def, cover3_cylinderSection] using
    h.measurable.comp (measurable_cylinderSection (p := p) (q := q))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem integrable_inner_bdd_op
    (J : L2Cylinder p q E) (w : Cylinder3 p q → E) (hw : (⇑J : Cylinder3 p q → E) =ᵐ[volume] w)
    (O : Cylinder3 p q → E →L[ℝ] E) (hO : AEStronglyMeasurable O volume)
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖O x‖ ≤ D) :
    Integrable (fun x => ⟪w x, O x (w x)⟫_ℝ) := by
  apply (L2.integrable_inner J (coefficientLp O hO hD J)).congr
  filter_upwards [hw, coefficientLp_ae O hO hD J] with x hx hy
  rw [hy, hx]

/-- The actual mollifier and actual differentiated mollifier in the
principal pairing supply all of the spatial jet, integration and
measurability hypotheses. The bounds on B and BA are coefficient bounds. -/
theorem repo_principal_pair_of_contDiff_cover [SecondCountableTopology (E →L[ℝ] E)]
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (B A C C' : Cylinder3 p q → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B volume) (hA : AEStronglyMeasurable A volume)
    {K M : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ M)
    (hK₀ : 0 ≤ K) (hM₀ : 0 ≤ M) {L : ℝ≥0} (hlip : LipschitzWith L (B ∘ cover3))
    (hBS : ∀ x u w, ⟪B x u,w⟫_ℝ = ⟪u,B x w⟫_ℝ)
    (j : Fin 3) (u : L2Cylinder p q E)
    (hCeq : ∀ x, C x = (B x).comp (A x))
    (hC : Continuous (C ∘ cover3)) (hC' : Continuous (C' ∘ cover3))
    (hCd : ∀ z : Point 2, HasDerivAt
      (fun s : ℝ => C (cover3 (z+s • (Pi.single j 1 : Point 2)))) (C' (cover3 z)) 0)
    (hSym : ∀ x v w, ⟪C x v,w⟫_ℝ = ⟪v,C x w⟫_ℝ)
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖C' x‖ ≤ D) (hD₀ : 0 ≤ D) :
    |⟪coefficientLp B hB hK u, repoKernelCLM hr i hp hq
        (coefficientLp A hA hM (repoDerivativeCLM hr i hp hq (Pi.single j 1 : Point 2) u))⟫_ℝ| ≤
      (D/2 + (L : ℝ)*M*(∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (Pi.single j 1)‖)) *
        ‖u‖^2 := by
  let v : Point 2 := Pi.single j 1
  let e := fun a : Fin 3 => (Pi.single a 1 : Point 2)
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let W := coveredKernel k u
  let W' := cylinderJet e [j] W
  let J := repoKernelCLM hr i hp hq u
  have hWae : (⇑J : Cylinder3 p q → E) =ᵐ[volume] W :=
    compactKernel_ae k b.continuous_normed b.hasCompactSupport_normed
      (repoKernel_tsupport_cell hr i hp hq) u
  have hWa' : (⇑(repoDerivativeCLM hr i hp hq v u) : Cylinder3 p q → E) =ᵐ[volume] W' :=
    repoDerivativeCLM_ae_jet hr i hp hq j u
  have hWs : ContDiff ℝ ∞ (W ∘ cover3) :=
    coveredKernel_contDiff b.hasCompactSupport_normed b.contDiff_normed (Lp.memLp u)
  have hW (z : Point 2) :
      HasDerivAt (fun s : ℝ => W (cover3 (z+s • v))) (W' (cover3 z)) 0 := by
    have ht : HasDerivAt (fun s : ℝ => z+s • v) v 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
    have hh := ((hWs.differentiable (by simp)) (z+(0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ht
    simpa only [W', cylinderJet_cover3, Chain.mixed_cons, zero_smul, add_zero] using hh
  have hWs' : Continuous (W' ∘ cover3) := by
    have he : W' ∘ cover3 = Chain.mixed e [j] (W ∘ cover3) :=
      funext (cylinderJet_cover3 e [j] W)
    rw [he]
    exact (Cusp.Composition.smooth e [j] hWs).continuous
  have hCm : Measurable C := meas_descend _ hC
  have hC'm : Measurable C' := meas_descend _ hC'
  have hWm : Measurable W := meas_descend _ hWs.continuous
  have hW'm : Measurable W' := meas_descend _ hWs'
  have hBC : ∀ᵐ x ∂volume, ‖C x‖ ≤ K*M := by
    filter_upwards [hK,hM] with x hk' hm'
    rw [hCeq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hk' hm' (norm_nonneg _) hK₀)
  have hGm : Measurable (fun x => 2 * ⟪W x,C x (W' x)⟫_ℝ + ⟪W x,C' x (W x)⟫_ℝ) := by
    have hev : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hev' : Continuous (fun z : E × E => ⟪z.1,z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact (measurable_const.mul (hev'.measurable.comp
      (hWm.prodMk (hev.measurable.comp (hCm.prodMk hW'm))))).add
      (hev'.measurable.comp (hWm.prodMk (hev.measurable.comp (hC'm.prodMk hWm))))
  have hGc (z : Point 2) : Continuous (fun t : ℝ =>
      2 * ⟪W (cover3 (z+t • v)), C (cover3 (z+t • v)) (W' (cover3 (z+t • v)))⟫_ℝ +
        ⟪W (cover3 (z+t • v)), C' (cover3 (z+t • v)) (W (cover3 (z+t • v)))⟫_ℝ) := by
    have ht : Continuous (fun t : ℝ => z+t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_const.mul ((hWs.continuous.comp ht).inner
      ((hC.comp ht).clm_apply (hWs'.comp ht)))).add
      ((hWs.continuous.comp ht).inner ((hC'.comp ht).clm_apply (hWs.continuous.comp ht)))
  exact repoKernelCLM_principal_bound hr i hp hq B A C' hB hA hK hM hM₀ hlip hBS
    v u W W' hWae hWa' hW C hCeq hCd hSym
    (integrable_inner_bdd_op J W hWae C hCm.aestronglyMeasurable hBC)
    (integrable_inner_bdd_op J W hWae C' hC'm.aestronglyMeasurable hD)
    hGm hGc hD hD₀

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_principal_pair_of_contDiff_cover
