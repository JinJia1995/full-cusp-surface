import FriedrichsActualConsistency
import FriedrichsKernelJetIdentity
import FriedrichsActualSourceValue
import Mathlib.Data.ENNReal.BigOperators

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ENNReal ContDiff
noncomputable section
set_option maxRecDepth 1100
set_option maxHeartbeats 700000
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Actual smoothing consistency with only the three coordinate
derivatives in L², expressed directly in the L² norm. -/
theorem repoKernel_consistency_of_first_jets
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hus : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (J : Fin 3 → L2Cylinder p q E)
    (hJ : ∀ j, (⇑(J j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] u) :
    ‖repoKernelCLM hr i hp hq U - U‖ ≤
      (Cusp.Cartesian.smoothingBump 2 hr i).rOut * ∑ j, ‖J j‖ := by
  let D := fun x : Cylinder3 p q => fderiv ℝ (u ∘ cover3) (cylinderSection x)
  have hD (z : Point 2) : D (cover3 z) = fderiv ℝ (u ∘ cover3) z := by
    ext d
    exact mixed_cover_periodic_value (fun d : Point 2 => d) [d] u (cover3_cylinderSection (cover3 z))
  have hDc (d : Point 2) : Continuous (fun z => fderiv ℝ (u ∘ cover3) z d) :=
    (hus.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDm (d : Point 2) : Measurable (fun x => ‖D x d‖ₑ) :=
    ((hDc d).measurable.comp measurable_cylinderSection).enorm
  have hDpath (z d : Point 2) : Continuous (fun t : ℝ => D (cover3 (z+t • d)) d) := by
    have he : (fun t : ℝ => D (cover3 (z+t • d)) d) = fun t : ℝ => fderiv ℝ (u ∘ cover3) (z+t • d) d :=
      funext fun t => congrArg (fun f : Point 2 →L[ℝ] E => f d) (hD _)
    rw [he]
    exact (hDc d).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hDeq (x : Cylinder3 p q) (d : Point 2) :
      D x d = (∑ j : Fin 3, (d j) • cylinderJet ax [j] u) x := by
    have he : (∑ j : Fin 3, d j • ax j) = d := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp [mul_ite]
    conv_lhs => rw [← he]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
    rfl
  have hAxis (j : Fin 3) : eLpNorm (cylinderJet ax [j] u) 2 volume = ENNReal.ofReal ‖J j‖ := by
    rw [← eLpNorm_congr_ae (hJ j), ← Lp.enorm_def, ofReal_norm]
  have hDist (d : Point 2) : eLpNorm (fun x => D x d) 2 volume ≤
      ‖d‖ₑ * ∑ j : Fin 3, ENNReal.ofReal ‖J j‖ := by
    rw [funext fun x => hDeq x d]
    refine (eLpNorm_sum_le (fun j _ => (((measurable_cylinderJet ax [j] u hus).const_smul (d j)).aestronglyMeasurable)) (by norm_num)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    refine (eLpNorm_const_smul_le (c := d j)).trans ?_
    rw [hAxis]
    simp only [← ofReal_norm]
    gcongr
    exact norm_le_pi_norm d j
  have hum : Measurable u := by
    simpa only [Function.comp_def, cover3_cylinderSection] using
      hus.continuous.measurable.comp (measurable_cylinderSection (p := p) (q := q))
  have hu : MemLp u 2 volume := MemLp.ae_eq hU (Lp.memLp U)
  have he : hu.toLp u = U := Lp.ext (hu.coeFn_toLp.trans hU.symm)
  have h := repoKernelCLM_consistency hr i hp hq u hum hu D
    (fun z => by rw [hD]; exact (hus.differentiable (by simp) z).hasFDerivAt)
    hDm hDpath _ hDist
  rw [he, ← Lp.enorm_def, ← ofReal_norm] at h
  have hsum : (∑ j : Fin 3, ENNReal.ofReal ‖J j‖) = ENNReal.ofReal (∑ j : Fin 3, ‖J j‖) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => norm_nonneg (J j)).symm
  rw [hsum, ← ENNReal.ofReal_mul (Cusp.Cartesian.smoothingBump 2 hr i).rOut_pos.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Cusp.Cartesian.smoothingBump 2 hr i).rOut_pos.le (Finset.sum_nonneg fun j _ => norm_nonneg (J j)))).mp h

omit [CompleteSpace E] in
/-- The differentiated actual kernel is the original smoother applied
to the unsmoothed first jet. -/
theorem repoDerivative_eq_smooth_first_jet
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hus : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (J : Fin 3 → L2Cylinder p q E)
    (hJ : ∀ j, (⇑(J j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] u) (j : Fin 3) :
    repoDerivativeCLM hr i hp hq (ax j) U = repoKernelCLM hr i hp hq (J j) := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hz : ∀ z ∉ kernelCell p q, k z = 0 := fun z h => image_eq_zero_of_nmem_tsupport (fun t => h (hs t))
  have h0 : u = cylinderJet ax [] u := funext fun x => (congrArg u (cover3_cylinderSection x)).symm
  have he₀ : coveredKernel k U = coveredKernel k (cylinderJet ax [] u) :=
    funext fun x => coveredKernel_congr k hz _ _ (hU.trans (Filter.EventuallyEq.of_eq h0)) x
  have he₁ : coveredKernel k (J j) = coveredKernel k (cylinderJet ax [j] u) :=
    funext fun x => coveredKernel_congr k hz _ _ (hJ j) x
  have hLp (β : List (Fin 3)) (hβ : β.length ≤ 1) : MemLp (cylinderJet ax β u) 2 volume := by
    cases β with
    | nil => rw [← h0]; exact MemLp.ae_eq hU (Lp.memLp U)
    | cons a β =>
      have he : β = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hβ))
      subst β
      exact MemLp.ae_eq (hJ a) (Lp.memLp (J a))
  have hh := coveredKernel_commute_smooth_jets k b.contDiff_normed b.hasCompactSupport_normed
    u hus (fun β => cylinderJet ax β u) 1 hLp (fun β _ x => cylinderJet_cover3 ax β u x) [j] (by simp)
  rw [← he₀,← he₁] at hh
  apply Lp.ext
  filter_upwards [repoDerivativeCLM_ae_jet hr i hp hq j U,
    compactKernel_ae k b.continuous_normed b.hasCompactSupport_normed hs (J j)]
    with x hx hy
  have hy' : repoKernelCLM hr i hp hq (J j) x = coveredKernel k (J j) x := hy
  rw [hx,hy']
  exact congrFun hh (cylinderSection x) |>.trans (congrArg _ (cover3_cylinderSection x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernel_consistency_of_first_jets
#print axioms Cusp.LocalConstruction.repoDerivative_eq_smooth_first_jet
