import MHDFourCusp.PressureSampleExtraPaid

/-! The four sample maps are priced on one compact set before ε is
chosen. Both sample errors are then estimated on the actual chart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Set
open PressureRows (Eigen Chart)
open Recovery.Product (Composition Data power lossTerm lowerCost)
open scoped ContDiff

private theorem grow_composition {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Q} {N n : ℕ} {U P P' : ℝ} {f : Q → F}
    (h : Composition N n K U P f) (hP : P ≤ P') : Composition N n K U P' f := by
  intro m T Y x hm hu hT hY hk hYt α hα hn
  have hh := h hm hu hT hY hk hYt α hα hn
  exact ⟨fun hs => (hh.sup hs).trans hP, fun hs =>
    (hh.high hs).trans (mul_le_mul_of_nonneg_right hP hT)⟩

structure SampleCosts (e : Eigen) (K : Set Q) (N : ℕ) (U P : ℝ) : Prop where
  nonneg : 0 ≤ P
  operator₁ : Composition (N-1) (N-1) K U P (projectedOp (e.scaled 1))
  forcing₁ : Composition (N-1) (N-1) K U P (projectedForceAt (e.scaled 1))
  operator₂ : Composition (N-1) (N-1) K U P (projectedOp (e.scaled 2))
  forcing₂ : Composition (N-1) (N-1) K U P (projectedForceAt (e.scaled 2))

theorem uniform_sample_costs {e : Eigen} {K : Set Q} {U : ℝ}
    (N : ℕ) (hK : IsCompact K) (hU : 0 ≤ U)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) : ∃ P, SampleCosts e K N U P := by
  obtain ⟨a,ha₀,ha⟩ := Recovery.Product.composition (N-1) (N-1) hK hU
    (fun z hz => projectedOp_smooth (regular_fixed (hr z hz) 1))
  obtain ⟨b,hb₀,hb⟩ := Recovery.Product.composition (N-1) (N-1) hK hU
    (fun z hz => projectedForceAt_smooth (regular_fixed (hr z hz) 1))
  obtain ⟨c,hc₀,hc⟩ := Recovery.Product.composition (N-1) (N-1) hK hU
    (fun z hz => projectedOp_smooth (regular_fixed (hr z hz) 2))
  obtain ⟨d,hd₀,hd⟩ := Recovery.Product.composition (N-1) (N-1) hK hU
    (fun z hz => projectedForceAt_smooth (regular_fixed (hr z hz) 2))
  exact ⟨a+b+c+d,⟨by positivity,
    grow_composition ha (by linarith), grow_composition hb (by linarith),
    grow_composition hc (by linarith), grow_composition hd (by linarith)⟩⟩

theorem SampleCosts.pair_paid {e : Eigen} {q : Chart} {x : Point} {K : Set Q}
    {N : ℕ} {m U P T : ℝ} (h : SampleCosts e K N U P) (d : Data q N m U x)
    (hr : (symbols e).RegularAt (state q x)) (hz : state q x ∈ K) (hT : 0 ≤ T)
    (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
    {α : Word} (hα : α ∈ Hierarchy.lower N) :
    m^power α * ‖error α (projectedOp (e.scaled 1))
      (projectedForceAt (e.scaled 1)) (state q) x‖ ≤ lowerCost N U P * (T + lossTerm q N m x) ∧
    m^power α * ‖error α (projectedOp (e.scaled 2))
      (projectedForceAt (e.scaled 2)) (state q) x‖ ≤ lowerCost N U P * (T + lossTerm q N m x) :=
  ⟨sample_error_paid d (regular_fixed hr 1) hz hT h.nonneg hy h.operator₁ h.forcing₁ hα,
   sample_error_paid d (regular_fixed hr 2) hz hT h.nonneg hy h.operator₂ h.forcing₂ hα⟩

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.uniform_sample_costs
#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.SampleCosts.pair_paid
