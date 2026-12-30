import MHDFourCusp.GeneralEntranceWeights

/-!
# The projected weak waves before pressure inversion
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
local notation (name := entryWeak) "Σ₁" => Sample c i B J N k n

open Pressure (normalized project)
def flat (s : Σ₁) (x : Point) := normalized i (s.basic x) (coord p)
def bundle (s : Σ₁) (x : Point) := Pressure.weakState i s.U s.ray (planeProj x)
def minor (s : Σ₁) (x : Point) := project (coord p) (s.flat x) (s.bundle x)

theorem nonzero {u : State} (hu : u ∈ Ω) : coord p (column i u) ≠ 0 :=
  (mul_pos gamma_pos hu).ne'

theorem flat_words :
    SmoothJetBound raw (N+1) (flat : Σ₁ → Point → State) :=
  base_words.comp c.compact state_mem
    (fun _ h => Pressure.normalized_smooth (c.zone h).1 (nonzero (c.zone h).1.1))

theorem bundle_words :
    SmoothJetBound raw N (fun (s : Σ₁) x => (s.ε^3)⁻¹ • s.bundle x) := by
  let g := fun j (s : Σ₁) x => ((s.ε^3)⁻¹ * weak i s.U s.ray j (planeProj x)) •
    column j (s.basic x)
  have h (j) : SmoothJetBound raw N (g j) :=
    (weak_words j).smul (base_words.reduce.comp c.compact state_mem
      (fun _ hu => column_smooth j (c.zone hu).1))
  apply (sum_words g h).germ
  intro s
  filter_upwards with x
  simp only [bundle,Pressure.weakState,Finset.smul_sum,smul_smul,g,basic,state]

theorem minor_words :
    SmoothJetBound raw N (fun (s : Σ₁) x => (s.ε^3)⁻¹ • s.minor x) := by
  have h : SmoothJetBound raw N (fun (s : Σ₁) x => (s.ε^3)⁻¹ • s.bundle x) := bundle_words
  apply (h.sub ((h.linear (coord p)).smul flat_words.reduce)).germ
  intro s
  filter_upwards with x
  rw [minor,map_smul,Pressure.project_apply,smul_sub,smul_smul]
  rfl

theorem split_wave (s : Σ₁) :
    ∀ᶠ x in 𝓝 s.raw, step normalIndex s.basic x =
      coord p (step normalIndex s.basic x) • s.flat x + s.gap x • s.minor x := by
  have near := s.near
  rw [← s.proj] at near
  filter_upwards [planeProj.continuous.continuousAt.eventually near] with x hx
  have diff : DifferentiableAt ℝ s.state (planeProj x) :=
    hx.2.1.diff.comp _ (Interaction.graph_hasFDerivAt hx.1.diff).differentiableAt
  have eq : step normalIndex s.basic x = fderiv ℝ s.state (planeProj x) (0,1) := by
    change fderiv ℝ (s.state ∘ planeProj) x (Cartesian.e normalIndex) = _
    rw [fderiv_comp _ diff planeProj.differentiableAt,planeProj.fderiv,
      ContinuousLinearMap.comp_apply,show planeProj (Cartesian.e normalIndex) = (0,1) from planeProj_long]
  rw [eq]
  exact Pressure.plane_split hx.1 hx.2.1 (nonzero hx.2.1.admissible.1)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.nonzero
#print axioms MHDFourCusp.MHD.General.Entry.Sample.flat_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.bundle_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.minor_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.split_wave
