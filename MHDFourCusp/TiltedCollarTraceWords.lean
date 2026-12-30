import MHDFourCusp.TiltedVectorGraph
import MHDFourCusp.CollarCenteredCutoff
import MHDFourCusp.PressureLeibniz

/-! The two exterior collars use ordinary Cartesian derivatives.
Restriction to the tilted cut is a regular chain rule there, with
no division by the spacing. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain Filter
open PressureWord (Index Word jet step jet_cons step_smooth jet_add jet_linear jet_zero)
open Divergence (Point dt dx)
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

def graphEvent (R : Space → ℝ) (y : Space) : Point := event (R y) y

theorem graphEvent_smoothAt {R : Space → ℝ} {x : Space}
    (hR : ContDiffAt ℝ ∞ R x) :
    ContDiffAt ℝ ∞ (graphEvent R) x :=
  (hR.smul contDiffAt_const).add (Cartesian.spatial 2).contDiff.contDiffAt

private theorem graphEvent_hasFDerivAt {R : Space → ℝ} {x : Space}
    (hR : DifferentiableAt ℝ R x) :
    HasFDerivAt (graphEvent R)
      ((fderiv ℝ R x).smulRight dt + Cartesian.spatial 2) x :=
  (hR.hasFDerivAt.smul_const dt).add (Cartesian.spatial 2).hasFDerivAt

private theorem graphEvent_word_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Space → ℝ} {F : Point → E} {x : Space}
    (hR : ContDiffAt ℝ ∞ R x) (hF : ContDiffAt ℝ ∞ F (graphEvent R x))
    (j : Fin 3) :
    Chain.directional es j (F ∘ graphEvent R) =ᶠ[𝓝 x]
      (step (some j) F ∘ graphEvent R) +
        (fun y => Chain.directional es j R y • step none F (graphEvent R y)) := by
  filter_upwards [Entry.diff_near hR,
    (graphEvent_smoothAt hR).continuousAt.tendsto.eventually (Entry.diff_near hF)] with y hy hfy
  change fderiv ℝ (F ∘ graphEvent R) y (es j) =
    step (some j) F (graphEvent R y) +
      (fderiv ℝ R y (es j)) • step none F (graphEvent R y)
  rw [(hfy.hasFDerivAt.comp y (graphEvent_hasFDerivAt hy)).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,Cartesian.spatial_single,map_add,map_smul,add_comm]
  rfl

/-- A single bound for every point of any regular collar, given
pointwise height jets and ordinary Cartesian jets at the physical
event. Smoothness is needed only locally, not on an artificial
continuation of the old solution. -/
theorem uniform_collar_trace_word {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ (R : Space → ℝ) (F : Point → E) (x : Space),
      ContDiffAt ℝ ∞ R x → ContDiffAt ℝ ∞ F (graphEvent R x) →
      (∀ β : List (Fin 3), 0 < β.length → β.length ≤ n → ‖mixed es β R x‖ ≤ A) →
      (∀ β : Word, β.length ≤ n → ‖jet β F (graphEvent R x)‖ ≤ B) →
      ∀ α : List (Fin 3), α.length ≤ n →
        ‖mixed es α (F ∘ graphEvent R) x‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨B,hB,?_⟩
    intro R F x _ _ _ hF α hα
    cases α with
    | nil => exact hF [] (by simp)
    | cons j α => simp at hα
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    let C' := B+C+2^n*(A*C)
    have hC' : 0 ≤ C' := by dsimp [C']; positivity
    refine ⟨C',hC',?_⟩
    intro R F x hR hF hRJ hFJ α hα
    have hG := graphEvent_smoothAt hR
    cases α with
    | nil =>
      have hp : 0 ≤ 2^n*(A*C) := by positivity
      exact (hFJ [] (by simp)).trans (by dsimp [C']; linarith only [hC,hp])
    | cons j α =>
      have hl : α.length ≤ n := by simpa using hα
      have hStep (i : Index) (β : Word) (hβ : β.length ≤ n) :
          ‖jet β (step i F) (graphEvent R x)‖ ≤ B := by
        rw [← jet_cons]
        exact hFJ _ (by simpa using Nat.succ_le_succ hβ)
      have hU (i : Index) (β : List (Fin 3)) (hβ : β.length ≤ n) :
          ‖mixed es β (step i F ∘ graphEvent R) x‖ ≤ C :=
        h R (step i F) x hR (step_smooth hF i)
          (fun w h₀ hw => hRJ w h₀ (hw.trans (Nat.le_succ n))) (hStep i) β hβ
      have hLeft := (step_smooth hF (some j)).comp x hG
      have hTime := (step_smooth hF none).comp x hG
      have hRate := Entry.dir_smooth es j hR
      have hp := LocalConstruction.mixed_smul_local_bound α x hA hRate hTime
        (fun β hβ => by
          rw [← mixed_cons]
          exact hRJ _ (by simp) (by simpa using Nat.succ_le_succ (hβ.trans hl)))
        (fun β hβ => hU none β (hβ.trans hl))
      have eq := (Germ.mixed_eventuallyEq es α (graphEvent_word_step hR hF j)).self_of_nhds
      rw [mixed_cons,eq]
      erw [Reg.mixed_add_local es α hLeft (hRate.smul hTime)]
      have hp' : ‖mixed es α (fun y => Chain.directional es j R y •
          step none F (graphEvent R y)) x‖ ≤ 2^n*(A*C) :=
        hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
          (mul_nonneg hA hC))
      exact (norm_add_le _ _).trans (((add_le_add (hU _ α hl) hp')).trans
        (by dsimp [C']; linarith only [hB]))

/-- The available exterior Cauchy estimate is on the normalized
perturbation of the rest state. Read from it both the physical
near-rest bound and the ordinary physical jets on the collar. -/
theorem collar_scaled_to_physical {F : Divergence.Field} {p : Point} (ε C : ℝ) (n : ℕ)
    (he : 0 < ε) (hF : ContDiffAt ℝ ∞ F p)
    (hJet : ∀ β : Word, β.length ≤ n →
      ‖jet β (fun z => ε⁻¹ • (F z-rest)) p‖ ≤ C) :
    ‖F p-rest‖ ≤ ε*C ∧
      ∀ β : Word, β.length ≤ n → ‖jet β F p‖ ≤ ‖rest‖+ε*C := by
  let U : Divergence.Field := fun z => ε⁻¹ • (F z-rest)
  let L : State →L[ℝ] State := ε • ContinuousLinearMap.id ℝ State
  have hs : ContDiffAt ℝ ∞ U p := contDiffAt_const.smul (hF.sub contDiffAt_const)
  have eu (x : Point) : L (U x) = F x-rest := by
    change ε • (ε⁻¹ • (F x-rest)) = _
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  have ef : F = (fun _ => rest) + (L ∘ U) := by
    funext x
    change F x = rest+L (U x)
    rw [eu]
    abel
  refine ⟨?_,?_⟩
  · rw [← eu]
    change ‖ε • U p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hJet [] (by simp)) he.le
  · intro β hβ
    rw [ef]
    erw [jet_add contDiffAt_const (L.contDiff.contDiffAt.comp _ hs),jet_linear hs]
    have hr : ‖jet β (fun _ : Point => rest) p‖ ≤ ‖rest‖ := by
      cases β with
      | nil => exact le_rfl
      | cons j α =>
        have hz : step j (fun _ : Point => rest) = 0 := by
          funext y; simp [step,Chain.directional]
        rw [jet_cons,hz]
        change ‖jet α (fun _ : Point => (0:State)) p‖ ≤ ‖rest‖
        rw [jet_zero,norm_zero]
        exact norm_nonneg _
    refine (norm_add_le _ _).trans (add_le_add hr ?_)
    change ‖ε • jet β U p‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hJet β hβ) he.le

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_collar_trace_word
#print axioms MHDFourCusp.MHD.GraphVector.collar_scaled_to_physical
