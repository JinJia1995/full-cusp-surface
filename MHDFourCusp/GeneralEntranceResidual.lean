import MHDFourCusp.GeneralEntranceArguments

/-!
# The physical remainder and the error in the tilted column
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryResidual) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Axis Eigen Chart)
open Pressure (normalized)

/-- The unit pressure branch e is rescaled by the actual signed row. -/
def chart (s : Σ₁) (e : Eigen) : Chart :=
  sectionChart i s.b s.ε s.a s.r s.ρ s.d s.U s.z s.V (e.scaled s.principalScale)
def vectorChange (s : Σ₁) (e : Eigen) (y : Point) :=
  s.principalScale • (e.vector (s.tiltedArgs y) - e.vector (s.planarArgs y))
def residualError (s : Σ₁) (e : Eigen) (y : Point) := s.remainder y - s.vectorChange e y

theorem signed (s : Σ₁) {e : Eigen} (he : e.ℓ = coord p) :
    (s.chart e).e.ℓ = s.read := by
  change s.principalScale⁻¹ • e.ℓ = _
  rw [he]
  rfl

theorem baseAt_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.baseAt s.target := by
  have h : ContDiffAt ℝ ∞ s.basic (s.returnMap s.target) := by
    rw [s.return_at]; exact s.basic_smooth
  exact h.comp _ s.return_smooth

theorem atlas_smooth (s : Σ₁) (hk : 2 ≤ k) : ContDiffAt ℝ ∞ s.atlas s.target := by
  have h : ContDiffAt ℝ ∞ s.position (s.returnMap s.target) := by
    rw [s.return_at]; exact s.position_local.self_of_nhds
  exact (h.comp _ s.return_smooth).congr_of_eventuallyEq (s.atlas_eq hk)

theorem residual_identity (s : Σ₁) (hk : 2 ≤ k) {e : Eigen}
    (hf : ∀ᶠ u in 𝓝 (s.baseAt s.target), e.vector (u,0) = normalized i u (coord p)) :
    (s.chart e).V =ᶠ[𝓝 s.target] fun y => s.oldMinor y +
      (s.thickness y)⁻¹ • s.residualError e y := by
  have ht : ∀ᶠ y in 𝓝 s.target, 0 < s.thickness y :=
    (PressureWord.step_smooth
      (s.atlas_smooth hk) normalIndex).continuousAt.eventually (lt_mem_nhds (s.thickness_pos hk))
  filter_upwards [s.cancel hk, s.baseAt_smooth.continuousAt.eventually hf, ht] with y h eq hp
  have flat : e.vector (s.planarArgs y) = s.oldFlat y := eq
  change (s.thickness y)⁻¹ • (step normalIndex s.resolved y -
    s.principalScale • e.vector (s.tiltedArgs y)) = _
  rw [h, residualError,vectorChange,flat,smul_sub s.principalScale,
    show s.principalScale • s.oldFlat y + s.thickness y • s.oldMinor y + s.remainder y -
        s.principalScale • e.vector (s.tiltedArgs y) =
        s.thickness y • s.oldMinor y + (s.remainder y -
        (s.principalScale • e.vector (s.tiltedArgs y) - s.principalScale • s.oldFlat y)) by abel,
    smul_add,inv_smul_smul₀ hp.ne']

variable {S : Type} {σ : S → Sample c i B J N k n} {K : Set Args} {e : Eigen}

theorem vector_scaled {a j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (hK : IsCompact K) (hc : Convex ℝ K)
    (hg : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ht : ∀ s, (σ s).tiltedArgs (σ s).target ∈ K)
    (hp : ∀ s, (σ s).planarArgs (σ s).target ∈ K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(a+1))⁻¹ • (σ s).vectorChange e y) := by
  have h : SmoothJetBound (target ∘ σ) j (fun s _ => gauge i (σ s).b) :=
    constant (B := J) fun s => by rw [Real.norm_eq_abs]; exact (σ s).ready.inlet.cost.width
  apply (h.smul (vector_error hk hN ha hJ h₂ hK hc hg ht hp)).germ
  intro s
  filter_upwards with y
  rw [vectorChange,principalScale,smul_smul,smul_smul,pow_succ,mul_inv]
  congr 1
  have pos := (σ s).pos
  field_simp
  ring

theorem residual_scaled {a j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (hK : IsCompact K) (hc : Convex ℝ K)
    (hg : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ht : ∀ s, (σ s).tiltedArgs (σ s).target ∈ K)
    (hp : ∀ s, (σ s).planarArgs (σ s).target ∈ K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(a+1))⁻¹ • (σ s).residualError e y) := by
  apply ((resample (remainder_scaled hk hN ha (by omega) hJ) σ).sub
    (vector_scaled hk hN ha hJ h₂ hK hc hg ht hp)).germ
  intro s
  filter_upwards with y
  rw [residualError,smul_sub]
  rfl

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signed
#print axioms MHDFourCusp.MHD.General.Entry.Sample.baseAt_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.atlas_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.residual_identity
#print axioms MHDFourCusp.MHD.General.Entry.Sample.vector_scaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.residual_scaled
