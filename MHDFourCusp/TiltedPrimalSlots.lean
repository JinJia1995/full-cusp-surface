import MHDFourCusp.TiltedPrimalTrace

/-! Recover the two raw components of the primal jet before comparing
two cuts. Product projections have norm at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart)
open Recovery.Product (pulledStateJet pulledPositionJet)
open scoped ContDiff

private def projectU : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ State _
private def projectX : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ State _))

private theorem raw_project_u (q : Chart) (F : Point → Point) :
    (fun x => projectU (primalTrace q F x)) = q.U ∘ F := by
  funext x
  simp [projectU,primalTrace,traceState,tracePosition,state,pack,Chart.data]

private theorem raw_project_x (q : Chart) (F : Point → Point) :
    (fun x => projectX (primalTrace q F x)) = q.Φ ∘ F := by
  funext x
  simp [projectX,primalTrace,traceState,tracePosition]

private theorem raw_primal_components (q : Chart) (F : Point → Point)
    (β : Word) (x : Point) (hs : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) :
    (jet β (primalTrace q F) x).1 = jet β (q.U ∘ F) x ∧
      (jet β (primalTrace q F) x).2.1.1 = jet β (q.Φ ∘ F) x := by
  have hh : ContDiffAt ℝ ∞ (primalTrace q F) x :=
    (traceState.contDiff.contDiffAt.comp _ hs).add
      (tracePosition.contDiff.contDiffAt.comp _ hX)
  exact ⟨(jet_linear hh projectU β).symm.trans
      (congrArg (fun f : Point → State => jet β f x) (raw_project_u q F)),
    (jet_linear hh projectX β).symm.trans
      (congrArg (fun f : Point → ℝ => jet β f x) (raw_project_x q F))⟩

private theorem raw_first_le (w : Q) : ‖w.1‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

private theorem raw_second_le (w : Q) : ‖w.2.1.1‖ ≤ ‖w‖ := by
  have h₁ : ‖w.2.1.1‖ ≤ ‖w.2.1‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖w.2.1‖ ≤ ‖w.2‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₃ : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  exact h₁.trans (h₂.trans h₃)

theorem raw_primal_component_bounds (q : Chart) (F : Point → Point)
    (β : Word) (x : Point) (hs : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) :
    ‖jet β (q.U ∘ F) x‖ ≤ ‖jet β (primalTrace q F) x‖ ∧
    ‖jet β (q.Φ ∘ F) x‖ ≤ ‖jet β (primalTrace q F) x‖ := by
  obtain ⟨hU,hφ⟩ := raw_primal_components q F β x hs hX
  rw [← hU,← hφ]
  exact ⟨raw_first_le (jet β (primalTrace q F) x),raw_second_le (jet β (primalTrace q F) x)⟩

theorem raw_primal_component_increments (q : Chart) (F : Point → Point)
    (β : Word) (x x₀ : Point)
    (hs : ContDiffAt ℝ ∞ (state q ∘ F) x) (hs₀ : ContDiffAt ℝ ∞ (state q ∘ F) x₀)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) (hX₀ : ContDiffAt ℝ ∞ (q.Φ ∘ F) x₀) :
    ‖jet β (q.U ∘ F) x-jet β (q.U ∘ F) x₀‖ ≤
      ‖jet β (primalTrace q F) x-jet β (primalTrace q F) x₀‖ ∧
    ‖jet β (q.Φ ∘ F) x-jet β (q.Φ ∘ F) x₀‖ ≤
      ‖jet β (primalTrace q F) x-jet β (primalTrace q F) x₀‖ := by
  obtain ⟨hU,hφ⟩ := raw_primal_components q F β x hs hX
  obtain ⟨hU₀,hφ₀⟩ := raw_primal_components q F β x₀ hs₀ hX₀
  let Δ : Q := jet β (primalTrace q F) x-jet β (primalTrace q F) x₀
  have h₁ := raw_first_le Δ
  have h₂ := raw_second_le Δ
  refine ⟨?_,?_⟩
  · simpa only [Δ,Prod.fst_sub,hU,hU₀] using h₁
  · simpa only [Δ,Prod.snd_sub,Prod.fst_sub,hφ,hφ₀] using h₂

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_primal_component_increments
