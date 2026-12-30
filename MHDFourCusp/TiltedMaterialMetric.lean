import MHDFourCusp.TiltedMaterialRegular

/-!
# Physical metric constants

The symmetrizer depends only on the physical state U. Its derivative
in a chart direction is measured using the U slot of the physical
first jets. Compactness is used before the multiplier is chosen.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart HasD)
open PressureEnergy (Graph vec partialD partial_eq)
open scoped ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fieldDerivativeNorm (F : State → E) (u : State) : ℝ := ‖fderiv ℝ F u‖

theorem field_compact {K : Set State} (hK : IsCompact K) (F : State → E)
    (hF : ∀ u ∈ K, ContDiffAt ℝ ∞ F u) :
    ∃ A ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∀ u ∈ K, ‖F u‖ ≤ A ∧ fieldDerivativeNorm F u ≤ H := by
  have ha : ContinuousOn (fun u => ‖F u‖) K :=
    fun u hu => (hF u hu).continuousAt.norm.continuousWithinAt
  have hd : ContinuousOn (fieldDerivativeNorm F) K :=
    fun u hu => ((hF u hu).fderiv_right (m := ∞)
      (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨A,hA⟩ := hK.bddAbove_image ha
  obtain ⟨H,hH⟩ := hK.bddAbove_image hd
  refine ⟨max 0 A,le_max_left _ _,max 0 H,le_max_left _ _,?_⟩
  intro u hu
  exact ⟨(hA ⟨u,hu,rfl⟩).trans (le_max_right _ _),(hH ⟨u,hu,rfl⟩).trans (le_max_right _ _)⟩

theorem field_derivative_apply (F : State → E) (u v : State) {H B : ℝ}
    (hf : fieldDerivativeNorm F u ≤ H) (hv : ‖v‖ ≤ B) :
    ‖fderiv ℝ F u v‖ ≤ H*B :=
  apply_le (A := fderiv ℝ F u) hf hv

end

theorem metric_compact {K : Set State} (hK : IsCompact K) (hΩ : K ⊆ Ω) :
    ∃ A ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∀ u ∈ K,
      ‖metric u‖ ≤ A ∧ fieldDerivativeNorm metric u ≤ H :=
  field_compact hK metric (fun _ hu => metric_smooth (hΩ hu))

theorem metric_state_compact {K : Set Q} (hK : IsCompact K)
    (hΩ : ∀ z ∈ K, z.1 ∈ Ω) :
    ∃ A ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∀ z ∈ K,
      ‖metric z.1‖ ≤ A ∧ fieldDerivativeNorm metric z.1 ≤ H := by
  have hU : Prod.fst '' K ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact hΩ z hz
  obtain ⟨A,hA,H,hH,h⟩ := metric_compact (hK.image continuous_fst) hU
  exact ⟨A,hA,H,hH,fun z hz => h _ ⟨z,hz,rfl⟩⟩

theorem metric_derivative {q : Chart} {p : Point} {H B : ℝ}
    (cut : ℝ → ℝ) (ν : ℝ) (h : Smooth q p)
    (hH : fieldDerivativeNorm metric (q.U p) ≤ H)
    (hB : ∀ i, ‖(gradient (state q) p i).1‖ ≤ B) :
    MetricDerivative (PressureEnergy.Solution.graph q cut ν) p (H*B) := by
  intro j
  let L := ContinuousLinearMap.fst ℝ State (Normal.Geometry (Fin 2) × PressureWord.H)
  have hs : DifferentiableAt ℝ (state q) p := h.packed.differentiableAt (by simp)
  let i : Index := match j with
    | .t => none
    | .a => normalIndex
    | .y k => sideIndex k
  have hv : vec j = Cartesian.e i := by cases j <;> rfl
  have hU := (HasD.eval hs (vec j)).linear L
  have hm := (metric_smooth h.valid.ambient).differentiableAt (by simp)
  have hd := (HasD.eval hm (L (PressureRows.D (vec j) (state q) p))).comp hU
  change ‖partialD j (metric ∘ L ∘ state q) p‖ ≤ _
  have hval : partialD j (metric ∘ L ∘ state q) p =
      fderiv ℝ metric (q.U p) (L (PressureRows.D (vec j) (state q) p)) :=
    (partial_eq hd.diff j).trans hd.value
  rw [hval,hv]
  exact field_derivative_apply metric (q.U p) _ hH (hB i)

/-- The top defect needs the amplitude itself. Only the physical
slot of the first jet occurs, so the exceptional derivative of
the spacing does not cost a factor of the inverse amplitude. -/
theorem metric_derivative_low_scaled {q : Chart} {p : Point} {H D ε : ℝ}
    (cut : ℝ → ℝ) (ν : ℝ) (h : Smooth q p)
    (hH : fieldDerivativeNorm metric (q.U p) ≤ H)
    (hl : SmallCoefficient.Low q p ε D) :
    MetricDerivative (PressureEnergy.Solution.graph q cut ν) p ((H*D)*ε) := by
  rw [mul_assoc]
  exact metric_derivative cut ν h hH hl.physical

theorem metric_derivative_low {q : Chart} {p : Point} {H D ε : ℝ}
    (cut : ℝ → ℝ) (ν : ℝ) (h : Smooth q p)
    (hH : fieldDerivativeNorm metric (q.U p) ≤ H)
    (hD : 0 ≤ D) (he : ε ≤ 1) (hl : SmallCoefficient.Low q p ε D) :
    MetricDerivative (PressureEnergy.Solution.graph q cut ν) p (H*D) :=
  metric_derivative cut ν h hH fun i =>
    (hl.physical i).trans (mul_le_of_le_one_right hD he)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
