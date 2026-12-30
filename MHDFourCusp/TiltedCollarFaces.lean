import MHDFourCusp.HighIncomingPrefix
import MHDFourCusp.HighTrialFace
import MHDFourCusp.LowerMatrixEntrance

/-!
# Initial compression, pressure trace and a nonempty physical interval

These estimates are simultaneous on the original entrance cell.
In particular the first time of the tilted history is strictly
positive in physical coordinates; the incoming chart extends for
a further positive physical interval in this very development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (event)
open MHD.PressureWord
open Compression (ReadyFace physicalPrefixes)
open MHD.Linearized (timingData)

theorem OrderChoice.Setup.faces (p : OrderChoice.Setup) (i : Family) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {N q n : ℕ} {F Y Z A W X : ℝ} {p₀ P : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Rates ε p.ρ (p.K i) τ i (actualChart u w p.ρ t) →
      let B := box ε (τ i) p.label
      let f := chart u w p.ρ
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      0 < B.start ∧ B.start < B.stop ∧
      B.stop ∈ physicalPrefixes (perturbedProblem ε ξ) B f ∧
      ReadyFace i B f p.δ ε (p.K i) ∧
      PressureTrace i B f ε (stateBound i p.ρ p.L (p.κ i) (p.M i)+1) (max 1 p.J) ∧
      (∀ z ∈ Icc B.lo B.hi, (timingData i).curvature/2 ≤ Hierarchy.curvature f (event B.start z)) ∧
      (∀ z ∈ Icc B.lo B.hi, dist (f.args (event B.start z)) (MHD.rest,0) ≤
        firstCost i p.L p.ρ (p.M i)*ε) := by
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), Leading.shift i p.L p.ρ*ε < i.k/50 :=
    (show ContinuousAt (fun e : ℝ => Leading.shift i p.L p.ρ*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using div_pos i.k_pos (show (0:ℝ) < 50 by norm_num))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds,
    reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos] with ε he fee reserve
  intro N q n F Y Z A W X p₀ P τ a x T U d ξ u w t h g hg rates B f cell
  have fit : Fits ε (τ i) p.δ B := box_fits h.time.pos _ p.label
  have hs : 0 < B.start := by
    rw [fit.start]
    exact (by norm_num : (0:ℝ) < 73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset (h.time.last i))).1.1.le)
  have ht : B.start < B.stop := by
    change τ i - ε^50 < τ i - 7*ε^50/8
    linarith only [pow_pos he.1 50]
  have ready := ReadyFace.of_cell h.time fit p.width p.range.1 rates cell.toCell fee.le
  have trace := cell.pressure_trace he.1 he.2 reserve (label_face h g hg p.width fit) fee.le
  have left := left_mem_Icc.mpr B.time
  exact ⟨hs,ht,cell.automatic_prefix,ready,trace,cell.curvature B.start left,
    fun z hz => (cell.points B.start left z hz).first⟩

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.faces
