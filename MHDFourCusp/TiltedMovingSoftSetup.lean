import MHDFourCusp.TiltedMovingSoftJets
import MHDFourCusp.TiltedJointCanonicalLast

/-!
# Reserving every lower row in the canonical height selection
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

/-- Calibration of the physical rows is chosen before the height and
the cut radius. Only the original region and low-jet bound are prescribed. -/
structure LayerSetup (e : Eigen) (K W : Set Q) (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles)
    (D V ρ d : ℝ) (N : ℕ) (B₀ : ℝ) where
  w : RowBounds
  M : ℝ
  L : ℝ
  P : ℝ
  A : ℝ
  H : ℝ
  R : ℝ
  J : ℝ
  C : ℝ
  eigen : w.e = e
  region : w.region = K
  low : w.low = B₀+1
  hH : 0 ≤ H
  compact : IsCompact w.region
  pressure : ∀ z ∈ w.region, z.1 ∈ Ω
  test : StripNorm.UniformTest (symbols w.e) Top.form w.region M L
  rows : ∀ ψ, Ξ.Mem ψ → w.Calibration t ψ (entryParent d) W N M L P A H R (D+1) (V+1) ρ J
  cover : Covers w N M L P C

variable {i : Family} {e : Eigen} {K W : Set Q} {t : Point →L[ℝ] ℝ} {Ξ : ClockProfiles}
  {D V ρ d B₀ G₀ L₁ H₁ Λ ν₀ Δ : ℝ} {N n : ℕ}

theorem setup_layers (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (d : ℝ) (N : ℕ)
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hB : V ≤ B₀) :
    Nonempty (LayerSetup e K W t Ξ D V ρ d N B₀) := by
  obtain ⟨M,L,P,A,H,R,G,J,B,T,_,_,hH,_,_,_,test,_,cal⟩ :=
    material_before_order_family t Ξ reg hΩ (entryParent_compact d)
      (show 1 ≤ D+1 by linarith) (show 1 ≤ V+1 by linarith) hρ
  obtain ⟨w,we,wK,wu,_,_,row⟩ := cal N (B₀+1) (add_le_add hB le_rfl)
  have compact : IsCompact w.region := wK.symm ▸ reg.compact
  have valid : StripNorm.UniformTest (symbols w.e) Top.form w.region M L := by
    rw [we,wK]
    exact test
  obtain ⟨C,_,fee⟩ := covers_orders w N M L P (by rw [wu]; linarith) compact valid
  exact ⟨w,M,L,P,A,H,R,J,C,we,wK,wu,hH,compact,by rw [wK]; exact hΩ,valid,row,fee⟩

namespace LayerSetup
variable (p : LayerSetup e K W t Ξ D V ρ d N B₀)

def height (p : LayerSetup e K W t Ξ D V ρ d N B₀) :=
  let sample : Cut := ⟨⟨0,0,e⟩,t,0,0,id,0,N⟩
  max (384*p.A*p.C*metricCost p.M p.L)
    (LowerMatrix.jointThreshold (max 0 (p.w.materialHeight p.A p.P p.H p.L p.R)) p.A
      (sample.inputCost p.P p.M p.L) (sample.coefficientBudget p.w p.M p.L p.P) (metricCost p.M p.L))

theorem reserve {c : ℝ} (plan : LowerMatrix.Plan G₀ L₁ H₁ c (max Λ p.height) ν₀ Δ) :
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ ∧ 384*p.A*p.C*metricCost p.M p.L ≤ c*ν₀ ∧
      ∀ k : Cut, k.N = N → LowerMatrix.Plan G₀ L₁ H₁ c
        (LowerMatrix.jointThreshold (max 0 (p.w.materialHeight p.A p.P p.H p.L p.R)) p.A
          (k.inputCost p.P p.M p.L) (k.coefficientBudget p.w p.M p.L p.P) (metricCost p.M p.L)) ν₀ Δ := by
  obtain ⟨le,small⟩ := max_le_iff.mp plan.central
  obtain ⟨hl,ht⟩ := max_le_iff.mp le
  obtain ⟨pay,box⟩ := max_le_iff.mp ht
  refine ⟨⟨plan.compression,plan.strength,plan.width,max_le hl small,plan.small,plan.tiny⟩,pay,?_⟩
  intro k hk
  refine ⟨plan.compression,plan.strength,plan.width,max_le ?_ small,plan.small,plan.tiny⟩
  unfold inputCost coefficientBudget sourceCost
  rw [hk]
  exact box

end LayerSetup

theorem PressureJets.move {k : Cut} {x : Point} {m ε : ℝ} {u w : RowBounds}
    (g : k.PressureJets u x m ε V ρ) (eq : u.region = w.region) (le : u.low ≤ w.low) :
    k.PressureJets w x m ε V ρ :=
  ⟨g.chart,eq ▸ g.center,g.positive,g.minimum,g.upper,g.first,g.spatial,
    fun β hb hn => (g.jets β hb hn).trans le⟩

theorem cutoff_weight {b : Box} {δ : ℝ} (hχ : b.χ = cutoff δ) (z : Space) :
    b.weight z ≤ 1 := by
  have ha : 0 ≤ cutoff δ (z 0) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hc : cutoff δ (z 0) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [Box.weight,hχ]
  exact pow_le_one₀ ha hc

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.setup_layers
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerSetup.reserve
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.PressureJets.move
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.cutoff_weight
