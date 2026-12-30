import MHDFourCusp.GeneralJetTrace

/-!
# Uniform bounds for the physical reference jets

All parameters in the label derivatives of the true Riemann
coefficients are evaluated on the prescribed compact family of
backgrounds and profiles. There is no development in the constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set
open Triple (constant linear)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R : ℝ}

theorem LabelJets.trace_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → ℝ → E} (hf : LabelJets f) (A : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ p a, |a| ≤ A → ‖Triple.trace (f p) a‖ ≤ M := by
  have hc : Continuous fun z : P × ℝ => Triple.trace (f z.1) z.2 :=
    hf.joint.prodMk (hf.slope.joint.prodMk hf.slope.slope.joint)
  obtain ⟨c,hc⟩ := (isCompact_univ.prod (isCompact_Icc (a := -A) (b := A)))
    |>.exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [eventually_ge_atTop c] with M hM
  intro p a ha
  exact (hc (p,a) ⟨mem_univ _,abs_le.mp ha⟩).trans hM

theorem column_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i : Family) :
    LabelJets (fun p a => projection (b p) (φ p) i a • column i (background (b p))) := by
  have hcol := at_background hb hc (column i) (column_smooth i)
  let L := ContinuousLinearMap.smulRightL ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
  exact (LabelJets.const (L.continuous.comp hcol)).clm_apply (projection_jets hb hc hf i)

theorem reference_cost (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0) (A : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ i p a, |a| ≤ A →
      let u := background (b p)
      let z := columnJet (b p) (φ p) i a
      ‖constant (genuine i u)‖ ≤ M ∧
      ‖linear (fderiv ℝ (genuine i) u) z‖ ≤ M ∧
      ‖z‖ ≤ M ∧
      ‖Triple.trace (deriv (projection (b p) (φ p) i)) a‖ ≤ M ∧
      ‖Triple.trace (V₂ (b p) (φ p) i) a‖ ≤ M ∧
      ‖Triple.trace (Q (b p) (φ p) i) a‖ ≤ M := by
  apply eventually_all.mpr
  intro i
  have hj := profile_jets h hf
  have gc := LabelJets.const (genuine_continuous hb hc i)
  have gj := column_jets hb hc hj i
  have dg : ∀ {u}, u ∈ oblique → ContDiffAt ℝ ∞ (genuine i) u :=
    PlaneEquations.speedDerivative_smooth i i
  have gl := LabelJets.const (at_background hb hc (fderiv ℝ (genuine i))
    (fun hu => (dg hu).fderiv_right (m := ∞) (by simp)))
  filter_upwards [gc.trace_bound A,(gl.clm_apply gj).trace_bound A,gj.trace_bound A,
    (projection_jets hb hc hj i).slope.trace_bound A,
    (V₂_jets hb hc h hf hs i).trace_bound A,(Q_jets hb hc h hf hs i).trace_bound A]
    with M h₀ h₁ h₂ h₃ h₄ h₅
  intro p a ha
  refine ⟨?_,?_,h₂ p a ha,h₃ p a ha,h₄ p a ha,h₅ p a ha⟩
  · rw [←Triple.trace_const a]
    exact h₀ p a ha
  · unfold columnJet
    rw [←Triple.trace_linear _ (gj.1 p).contDiffAt]
    exact h₁ p a ha

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.reference_cost
