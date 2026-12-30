import MHDFourCusp.TiltedMovingSoftSetup

/-!
# The canonical geometry and physical coefficients of a layer plan
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open PressureRows (Eigen Chart)
open PressureEnergy (Space)
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.ClockVariation (cutoff variation_on_parent)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open MeasureTheory

variable {i : Family} {e : Eigen} {K W : Set Q} {t : Point →L[ℝ] ℝ} {Ξ : ClockProfiles}
  {D V ρ d B₀ G₀ L₁ H₁ Λ ν₀ Δ : ℝ} {N n : ℕ}

variable {Z : ℝ}

def LayerSetup.program (p : LayerSetup e K W t Ξ D V ρ d N B₀)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hB : 0 ≤ B₀) (plan : LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) (max Λ p.height) ν₀ Δ)
    (hZ : 0 ≤ Z) (Y E : ℝ) : LayerPlan where
  N := N
  w := p.w
  t := t
  Ξ := Ξ
  X := entryParent d
  a := bottom d
  d := CartesianEnergy.top d
  M := p.M
  L := p.L
  P := p.P
  c := i.k/2
  A := p.A
  H := p.H
  C := p.C
  ν₀ := ν₀
  κ := clockFactor i
  cap := (51/50)*i.k
  width := Δ
  area := (2*Real.pi)^2
  η := collarFloor i (Δ/2)
  low := B₀
  face := Y
  variation := Z
  entry := E
  hκ := clockFactor_pos i
  hcap := mul_nonneg (by norm_num) i.k_pos.le
  hwidth := plan.width
  harea := by positivity
  hη := collarFloor_pos i (half_pos plan.width)
  hlow := hB
  hvar := hZ
  enough := p.low.ge
  region := p.compact
  pressure := p.pressure
  test := p.test
  time := ht
  normal := hb
  side := hy
  compact := entryParent_compact d
  coefficients := p.cover
  payment := (p.reserve plan).2.1

theorem canonical_variation (d : ℝ) :
    ∃ Z ≥ (0:ℝ), ∀ {δ s : ℝ} (hw : 0 < δ) (hs : 0 ≤ s), δ ≤ d →
      Hierarchy.cutVariation (entryBox hw hs) ≤ Z := by
  obtain ⟨Z,hZ,variation⟩ := variation_on_parent (bottom d) (CartesianEnergy.top d)
  refine ⟨Z,hZ,?_⟩
  intro δ s hw hs le
  let b := entryBox hw hs
  have sub : Icc b.lo b.hi ⊆ Icc (bottom d) (CartesianEnergy.top d) := CartesianEnergy.cells le
  unfold Hierarchy.cutVariation Box.slope
  rw [entryBox_cutoff]
  refine variation b.sides sub hw ?_
  intro z hz
  have hl : -δ ≤ z 0 := by simpa only [CartesianEnergy.bottom_zero] using
    (show bottom δ 0 ≤ z 0 from hz.1 0)
  have hh : z 0 ≤ δ := by simpa only [CartesianEnergy.top_zero] using
    (show z 0 ≤ CartesianEnergy.top δ 0 from hz.2 0)
  exact abs_le.mpr ⟨by linarith only [hl,hw],by linarith only [hh,hw]⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_variation
