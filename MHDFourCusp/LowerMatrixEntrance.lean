import MHDFourCusp.LowerMatrixFloor
import MHDFourCusp.EntranceCellLow

/-!
# Exterior separation on the incoming cells

The quadratic lower bound is inherited from the perturbed label
estimate. The periodic extension used in the pressure strip agrees
with the local inverse on a neighbourhood of each point of the cell.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B)
include h g hg hd hf


theorem label_floor : B.On (fun z => lower i * (z (some 0))^2 ≤ (chart u w ρ).J z) := by
  intro s hs z hz
  have ht : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [hf.start,hs.1,h.time.short],hs.2.trans_lt hf.stop⟩
  have hl : |z 0| < ρ/2 :=
    inner_label g.size.1 (abs_le.mp ((hf.labels hz).trans hd))
  rw [LowerMatrix.label,space_event,(spacing_germ t ht hl _).eq_of_nhds]
  have h₀ := (g.incoming s (interior_subset ht)).2
  exact (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg h.time.pos.le (sub_nonneg.mpr h₀.le)))
    (lower_pos i).le).trans (g.shape hg h.threshold h.gain ht hl _).1

theorem label_face : LowerMatrix.Face B (chart u w ρ) (lower i) := by
  intro z hz
  have he := label_floor h g hg hd hf B.start (left_mem_Icc.mpr B.time) z hz
  dsimp only at he
  rw [LowerMatrix.label] at he
  exact he

theorem label_exterior (hΔ : 0 < Δ) :
    LowerMatrix.Exterior B (chart u w ρ) (Δ*ε^2) (LowerMatrix.floor (lower i) Δ * ε^4) := by
  intro s hs z hz hl
  have he := label_floor h g hg hd hf s hs z hz
  refine le_trans ?_ he
  have hi := pow_le_pow_left₀ (by positivity) hl.le 2
  rw [sq_abs] at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (lower_pos i).le)
  unfold LowerMatrix.floor
  linarith only [mul_nonneg (lower_pos i).le (sq_nonneg (Δ*ε^2))]

theorem Cell.prepare (c : Cell q ρ L κ M K B u w) (hr : LowRadius i κ H)
    (hδ : 0 < δ) (hA : 1 ≤ A) (hS : 1 ≤ S)
    (p : LowerMatrix.Plan G A S (fraction i) Λ ν₀ Δ) :
    ∃ E D₁ C₁ : ℝ, 0 < E ∧ 0 < D₁ ∧ 0 < C₁ ∧ ∃ v,
      LowerMatrix.Profile v (Δ*ε^2) ∧
      Tube B (chart u w ρ) v rest κ E D₁ (fraction i * ε) ∧
      Bounds B (chart u w ρ) v (ν₀/ε) (Δ*ε^2) (fraction i * ε) C₁ ∧
      LowerMatrix.Prepared B (chart u w ρ) v (ν₀/ε) G A S (fraction i * ε) Λ
        (LowerMatrix.floor (lower i) Δ * ε^4) (ν₀/ε) := by
  obtain ⟨E,D₁,hE,hD,ht⟩ := c.tube
  obtain ⟨C₁,hC,ha⟩ := c.low hr hδ hf
  exact ⟨E,D₁,C₁,hE,hD,hC,p.prepare ht ha hA hS h.time.pos h.time.small le_rfl
    (LowerMatrix.floor_pos (lower_pos i) p.width) (label_exterior h g hg hd hf p.width)⟩

end MHDFourCusp.Terminal.EntranceCell
end
