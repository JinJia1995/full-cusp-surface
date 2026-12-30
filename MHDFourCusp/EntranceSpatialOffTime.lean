import MHDFourCusp.EntranceTimeAllRows

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy)
open scoped ContDiff

/-- With the time slot set to zero the physical array is unchanged.
In particular a derivative of this column never differentiates the
inverse lapse or the explicit tilt slopes. -/
theorem entrance_spatial_only_value (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (ξ : Grad Q) (hξ : ξ none = 0) :
    entrancePressureOperator q t d₀ g x ξ =
      operator q.e (state q (affineClock t d₀ g x)) ξ := by
  have hmask : spatialMask ξ = ξ := by
    funext j
    by_cases hj : j = none
    · subst j
      simp [spatialMask,hξ]
    · simp [spatialMask,hj]
  simp only [entrancePressureOperator,ContinuousLinearMap.comp_apply,
    physicalTiltedArrayCLM_apply,physicalTiltedArray,hmask,timeMask,sideMask,hξ,
    Pi.single_zero,smul_zero,Finset.sum_const_zero,sub_zero,add_zero]

theorem entrance_spatial_only_step (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (i : Index) (ξ : Grad Q)
    (hξ : ξ none = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ a : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy a) g z) x) :
    step i (entrancePressureOperator q t d₀ g) x ξ =
      step i (operator q.e ∘ state q ∘ affineClock t d₀ g) x ξ := by
  let ev := ContinuousLinearMap.apply ℝ Rows ξ
  let P := entrancePressureOperator q t d₀ g
  let O := operator q.e ∘ state q ∘ affineClock t d₀ g
  have hP := (entrance_pressure_operator_smooth q t d₀ g x h hq hg hgn ha).differentiableAt (by simp)
  have hO := ((op_smooth h.regular).comp x hq).differentiableAt (by simp)
  have h₁ := ev.hasFDerivAt.comp x hP.hasFDerivAt
  have h₂ := ev.hasFDerivAt.comp x hO.hasFDerivAt
  have he : (ev ∘ P) =ᶠ[𝓝 x] (ev ∘ O) := Eventually.of_forall
    fun y => entrance_spatial_only_value q t d₀ g y ξ hξ
  have h₃ := h₂.congr_of_eventuallyEq he
  exact DFunLike.congr_fun (h₁.unique h₃) (Cartesian.e i)

/-- Every noncentral singleton is either a derivative of the unclocked
spatial columns or a transverse/normal derivative of the same actual
time column. The central off-time input contains no clock derivative. -/
theorem entrance_clock_other_spatial_split (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ a : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy a) g z) x) :
    let z := state q ∘ affineClock t d₀ g
    let P := entrancePressureOperator q t d₀ g
    let O := operator q.e ∘ z
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    clockOther α P z x =
      α.count none • step none O x (spatialMask (W none)) +
      ∑ i ∈ Finset.univ.erase (none : Index), α.count i •
        (step i O x (spatialMask (W i)) + step i P x (timeMask (W i))) := by
  intro z P O W
  have hmask (ξ : Grad Q) : spatialMask ξ none = 0 := by simp [spatialMask]
  have hparts (ξ : Grad Q) : ξ = spatialMask ξ + timeMask ξ := by
    funext j
    by_cases hj : j = none
    · subst j
      simp [spatialMask,timeMask]
    · simp [spatialMask,timeMask,Pi.single_apply,hj]
  have hspace (i : Index) (ξ : Grad Q) :
      step i P x (spatialMask ξ) = step i O x (spatialMask ξ) :=
    entrance_spatial_only_step q t d₀ g x i (spatialMask ξ) (hmask ξ) h hq hg hgn ha
  have hsplit (i : Index) : step i P x (W i) =
      step i O x (spatialMask (W i)) + step i P x (timeMask (W i)) := by
    conv_lhs => rw [hparts (W i), map_add, hspace]
  change α.count none • step none P x (spatialMask (W none)) +
    (∑ i ∈ Finset.univ.erase (none : Index), α.count i • step i P x (W i)) = _
  simp only [hspace,hsplit]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_spatial_only_step

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_clock_other_spatial_split
