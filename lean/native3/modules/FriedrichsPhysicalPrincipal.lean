import FriedrichsCylinderFluxIntegral
import FriedrichsEnergyTime
import FriedrichsActualSourceValue

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff InnerProductSpace NNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private theorem meas_descend {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : Cylinder3 p q → Y) (h : Continuous (F ∘ cover3)) : Measurable F := by
  simpa only [Function.comp_def, cover3_cylinderSection] using
    h.measurable.comp (measurable_cylinderSection (p := p) (q := q))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem physical_integrable_inner_bdd_op
    (J : L2Cylinder p q E) (w : Cylinder3 p q → E) (hw : (⇑J : Cylinder3 p q → E) =ᵐ[volume] w)
    (O : Cylinder3 p q → E →L[ℝ] E) (hO : AEStronglyMeasurable O volume)
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖O x‖ ≤ D) :
    Integrable (fun x => ⟪w x, O x (w x)⟫_ℝ) := by
  apply (L2.integrable_inner J (coefficientLp O hO hD J)).congr
  filter_upwards [hw, coefficientLp_ae O hO hD J] with x hx hy
  rw [hy, hx]

omit [CompleteSpace E] in
/-- Exact unregularized transport pairing of a smooth difference with
one actual first derivative. No support premise on the two paths. -/
theorem physical_principal_pair [SecondCountableTopology (E →L[ℝ] E)]
    (B A C C' : Cylinder3 p q → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B volume) (hA : AEStronglyMeasurable A volume)
    {K M : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ M)
    (hK₀ : 0 ≤ K) (hBS : ∀ x u w, ⟪B x u,w⟫_ℝ = ⟪u,B x w⟫_ℝ)
    (j : Fin 3) (W : Cylinder3 p q → E) (J J' : L2Cylinder p q E)
    (hWs : ContDiff ℝ ∞ (W ∘ cover3))
    (hWae : (⇑J : Cylinder3 p q → E) =ᵐ[volume] W)
    (hWa' : (⇑J' : Cylinder3 p q → E) =ᵐ[volume] cylinderJet
        (fun a : Fin 3 => (Pi.single a 1 : Point 2)) [j] W)
    (hCeq : ∀ x, C x = (B x).comp (A x))
    (hC : Continuous (C ∘ cover3)) (hC' : Continuous (C' ∘ cover3))
    (hCd : ∀ z : Point 2, HasDerivAt
      (fun s : ℝ => C (cover3 (z+s • (Pi.single j 1 : Point 2)))) (C' (cover3 z)) 0)
    (hSym : ∀ x v w, ⟪C x v,w⟫_ℝ = ⟪v,C x w⟫_ℝ)
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖C' x‖ ≤ D) :
    |⟪coefficientLp B hB hK J, coefficientLp A hA hM J'⟫_ℝ| ≤ D/2 * ‖J‖^2 := by
  let v : Point 2 := Pi.single j 1
  let e := fun a : Fin 3 => (Pi.single a 1 : Point 2)
  let W' := cylinderJet e [j] W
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
  have h₁ : Integrable (fun x => ⟪W x,C x (W' x)⟫_ℝ) := by
    apply (L2.integrable_inner J (coefficientLp C hCm.aestronglyMeasurable hBC J')).congr
    filter_upwards [hWae,hWa',coefficientLp_ae C hCm.aestronglyMeasurable hBC J'] with x hx hd hh
    rw [hx,hh,hd]
  have hs : (∫ x, ‖W x‖^2) = ‖J‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hWae] with x hx
    rw [← hx, real_inner_self_eq_norm_sq]
  have hnorm : Integrable (fun x => ‖W x‖^2) := by
    apply (L2.integrable_inner J J).congr
    filter_upwards [hWae] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  have hI : ⟪coefficientLp B hB hK J, coefficientLp A hA hM J'⟫_ℝ =
      ∫ x, ⟪W x,C x (W' x)⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hWae,hWa',coefficientLp_ae B hB hK J,coefficientLp_ae A hA hM J'] with x hx hd hb ha
    rw [hb,ha,hx,hd,hCeq,hBS]
    rfl
  rw [hI, ← hs]
  exact cylinder_principal_pair_integral_bound v W W' C C' hW hCd hSym
    (physical_integrable_inner_bdd_op J W hWae C hCm.aestronglyMeasurable hBC) h₁
    (physical_integrable_inner_bdd_op J W hWae C' hC'm.aestronglyMeasurable hD)
    hGm hGc hD hnorm

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.physical_principal_pair
