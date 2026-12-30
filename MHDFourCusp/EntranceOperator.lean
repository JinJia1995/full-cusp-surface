import MHDFourCusp.EntranceCurlRows
import MHDFourCusp.TiltedPhysicalArray

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem entrance_word_pressure_operator
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let H := Top.entranceWordColumn q t d₀ g α
    let X := PressureEnergy.Graph.diff H p
    let a := fun i : Fin 2 => t x * D (dy i) g x
    assemble (StripNorm.rowError (Top.c q p) X) =
      operator q.e (state q p) (physicalTiltedArray (g x) a
        (gradient (jet α (state q ∘ F)) x)) := by
  let F := affineClock t d₀ g
  let p := F x
  let H := nativeAffineWord t d₀ g α (state q)
  let a := fun i : Fin 2 => t x * D (dy i) g x
  let ξ := gradient (jet α (state q ∘ F)) x
  have hsteps (i : Axis) := native_affine_word_steps t d₀ g α x (state q) i
    ht hb (hy i) hg h0 hgb hInv hL
  have ht' : gradient H p none = (g x)⁻¹ • ξ none := (hsteps 0).1
  have hb' : gradient H p normalIndex = ξ normalIndex := (hsteps 0).2.1
  have hi' (i : Axis) : gradient H p (sideIndex i) = ξ (sideIndex i) -
      (a i / g x) • ξ none := (hsteps i).2.2
  have hξ : gradient H p = physicalTiltedArray (g x) a ξ := by
    funext j
    cases j with
    | none =>
      simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two] using ht'
    | some j =>
      fin_cases j
      · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,normalIndex,Fin.sum_univ_two] using hb'
      · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two,
          smul_neg,sub_eq_add_neg,smul_smul,div_eq_mul_inv,mul_comm] using hi' 0
      · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two,
          smul_neg,sub_eq_add_neg,smul_smul,div_eq_mul_inv,mul_comm] using hi' 1
  have hd (j : PressureEnergy.Dir) :
      PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α) p j =
        StripNorm.column (gradient H p (index j)) := column_diff hL j
  change assemble (StripNorm.rowError (Top.c q p)
    (PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α) p)) = _
  rw [funext hd, hξ, operator_apply]
  rfl


/-- Continuous-linear form of the physical array mask. The tilt supplied
here is undivided: the reciprocal lapse is inserted exactly here. -/
def physicalTiltedArrayCLM (g : ℝ) (a : Fin 2 → ℝ) : Grad Q →L[ℝ] Grad Q :=
  ContinuousLinearMap.pi (fun j => if j = none then 0 else ContinuousLinearMap.proj j) +
    g⁻¹ • (ContinuousLinearMap.pi
      (fun j => if j = none then ContinuousLinearMap.proj none else 0) -
        ∑ i, a i • ContinuousLinearMap.pi
          (fun j => if j = sideIndex i then ContinuousLinearMap.proj none else 0))

theorem physicalTiltedArrayCLM_apply (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    physicalTiltedArrayCLM g a ξ = physicalTiltedArray g a ξ := by
  funext j
  simp only [physicalTiltedArrayCLM,physicalTiltedArray,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.pi_apply,spatialMask,timeMask,sideMask,Pi.single_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
  split_ifs <;> simp_all [sideIndex] <;> split_ifs <;> simp_all

/-- The coefficient to differentiate at fixed tilted time. -/
def entrancePressureOperator (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : Grad Q →L[ℝ] Rows :=
  (operator q.e (state q (affineClock t d₀ g x))).comp
    (physicalTiltedArrayCLM (g x) (fun i => t x * D (dy i) g x))


/-- Attach the signed commutator to the actual rowError of the entrance column.
The forcing identity is a germ for the uncommuted pulled solution. -/
theorem entrance_commuted_rows
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun z => entrancePressureOperator q t d₀ g z
        (gradient (state q ∘ affineClock t d₀ g) z)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let u := state q ∘ F
    let H := Top.entranceWordColumn q t d₀ g α
    let P := entrancePressureOperator q t d₀ g
    let X := PressureEnergy.Graph.diff H p
    StripNorm.rowError (Top.c q p) X =
      extract (jet α (forcing q.e ∘ u) x - jet α P x (gradient u x) -
        α.count none • step none P x (Pi.single none (jet α u x)) -
        clockOther α P u x - interior 2 α P (gradient u) x) := by
  let F := affineClock t d₀ g
  let P := entrancePressureOperator q t d₀ g
  have ha := entrance_word_pressure_operator q t d₀ g x α ht hb hy hg h0 hgb hInv hL
  have hb' := clock_commuted_source (state q ∘ F) P (forcing q.e ∘ (state q ∘ F))
    x α hq hP hF hα
  dsimp only at ha ⊢
  change _ = extract _
  rw [← extract_assemble (e := StripNorm.rowError
    (Top.c q (F x)) (PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α) (F x))), ha]
  simpa only [P, entrancePressureOperator, ContinuousLinearMap.comp_apply,physicalTiltedArrayCLM_apply] using
    congrArg extract hb'

end MHDFourCusp.MHD.PressureWord.Recovery.Product

