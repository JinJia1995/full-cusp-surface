import FriedrichsRepoActualLow
import FriedrichsKernelJetIdentity

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- The actual source state's positive jets charge at most the known
profile jets plus the unsmoothed perturbation jets. -/
theorem repo_actual_state_positive_jet
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E) (m : ℕ)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (α : List (Fin 3)) (ha : α.length ≤ m)
    (hF : MemLp (cylinderJet ax α f) 2 volume) :
    let V := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x
    MemLp (cylinderJet ax α V) 2 volume ∧
      (eLpNorm (cylinderJet ax α V) 2 volume).toReal ≤ ‖hF.toLp _‖ + ‖W α‖ := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let g := coveredKernel k U
  let V := fun x => f x + g x
  let w := repoKernelCLM hr i hp hq (W α)
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hzero : ∀ z ∉ kernelCell p q, k z = 0 :=
    fun z hx => image_eq_zero_of_nmem_tsupport (fun hz => hx (hs hz))
  have h0 (x : Cylinder3 p q) : u x = cylinderJet ax [] u x :=
    (congrArg u (cover3_cylinderSection x)).symm
  have hUg : g = coveredKernel k (cylinderJet ax [] u) := by
    funext x
    exact coveredKernel_congr k hzero _ _ (hU.trans (Filter.Eventually.of_forall h0)) x
  have hWg : coveredKernel k (W α) = coveredKernel k (cylinderJet ax α u) := by
    funext x
    exact coveredKernel_congr k hzero _ _ (hW α ha) x
  have hLp (β : List (Fin 3)) (hβ : β.length ≤ m) : MemLp (cylinderJet ax β u) 2 volume :=
    MemLp.ae_eq (hW β hβ) (Lp.memLp (W β))
  have he := coveredKernel_commute_smooth_jets k b.contDiff_normed b.hasCompactSupport_normed
    u hu (fun β => cylinderJet ax β u) m hLp (fun β _ x => cylinderJet_cover3 ax β u x) α ha
  rw [← hUg, ← hWg] at he
  have hEq : cylinderJet ax α g = coveredKernel k (W α) := by
    funext x
    exact congrFun he (cylinderSection x) |>.trans (congrArg _ (cover3_cylinderSection x))
  have hw : (⇑w : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α g := by
    rw [hEq]
    exact compactKernel_ae k b.continuous_normed b.hasCompactSupport_normed hs (W α)
  have hg : ContDiff ℝ ∞ (g ∘ cover3) := coveredKernel_contDiff b.hasCompactSupport_normed b.contDiff_normed (Lp.memLp U)
  let F := hF.toLp (cylinderJet ax α f)
  have hVF : (⇑(F+w) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α V := by
    filter_upwards [Lp.coeFn_add F w, hF.coeFn_toLp, hw] with x hadd hfx hwx
    rw [hadd, Pi.add_apply, hfx, hwx]
    exact (cylinderJet_add α f g hf hg x).symm
  refine ⟨MemLp.ae_eq hVF (Lp.memLp (F+w)), ?_⟩
  change (eLpNorm (cylinderJet ax α V) 2 volume).toReal ≤ ‖F‖ + ‖W α‖
  rw [← eLpNorm_congr_ae hVF, ← Lp.norm_def]
  exact (norm_add_le _ _).trans (add_le_add_left (repoKernelCLM_contraction hr i hp hq (W α)) _)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_state_positive_jet
