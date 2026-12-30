import MHDFourCusp.GeneralParityMinima
import MHDFourCusp.GeneralPhysicalCompact

/-!
# Uniform formation with four equal leading times on the full field interval
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Set Filter Topology
open scoped ContDiff
open Comparison (PhysicalBall)
variable (σ : Signs)

def prediction (b : ↥fields) : Family → Localization.Profile :=
  timingData b.property (test (a := label σ) b.property (plane σ b)
    (positive σ b) (minimum σ b) (curvature σ b) (separated σ b))

def offset : ℝ := Bump.q + (1/Bump.m) * Bump.ψ Bump.q

theorem leading (b : ↥fields) (i : Family) :
    (prediction σ b i).τ = 1 / Bump.m ∧ (prediction σ b i).ξ = σ.value i * offset := by
  have eq : Bump.ψ (label σ i) = Bump.ψ Bump.q := by
    rcases σ.unit i with h|h <;> simp [label,h,Bump.even]
  unfold prediction
  rw [timingData_τ, timingData_ξ, common_time,projection_weighted,eq]
  refine ⟨rfl,?_⟩
  unfold offset label
  ring

theorem earlier_iff (b : ↥fields) (i j : Family) {γ : ℝ} (hγ : 0 < γ) :
    EarlierBy (prediction σ b i) (prediction σ b j) γ ↔
      (prediction σ b i).σ + γ ≤ (prediction σ b j).σ := by
  have hk (l : Family) : (prediction σ b l).k = Bump.m := by
    rw [prediction, timingData_k, common_rate]
  rw [EarlierBy, hk, hk]
  simp only [not_le.mpr (lt_add_of_pos_right Bump.m hγ), false_or, true_and]

/-- Uniform formation for a genuine continuum of backgrounds and profiles.
Only the finite time corrections can give a strict comparison here. -/
theorem formation (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ γ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ b : ↥fields, ∃ t y x l R G U,
          PlaneResult b (pulse σ b) ε ρ d (prediction σ b) t y x l R G U ∧
          PhysicalBall A (max m 16) d (prediction σ b) t x l N P b ε ρ (pulse σ b)
            (fun i j => (prediction σ b i).σ + γ ≤ (prediction σ b j).σ) := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := uniform_from_minima m
    (b := (Subtype.val : ↥fields → ℝ)) (a := fun _ => label σ) (D := 1)
    (fun b => mem_fields.mp b.property) continuous_subtype_val (plane σ) (jets σ)
    (supported σ) (positive σ) (minimum σ) (curvature σ) (separated σ)
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,run⟩ := all ρ hρ
  refine ⟨A,hA,?_⟩
  intro γ hg
  obtain ⟨ε₀,hε₀,solve⟩ := run γ hg
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he b
  have e : (fun i j => (prediction σ b i).σ + γ ≤ (prediction σ b j).σ) =
      (fun i j => EarlierBy (prediction σ b i) (prediction σ b j) γ) :=
    funext fun i => funext fun j => propext (earlier_iff σ b i j hg).symm
  rw [e]
  exact solve ε he b

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.leading
#print axioms MHDFourCusp.MHD.General.EqualRates.earlier_iff
#print axioms MHDFourCusp.MHD.General.EqualRates.formation
