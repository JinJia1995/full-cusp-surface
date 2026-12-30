import MHDFourCusp.EntranceCellEnergy
import MHDFourCusp.PressureHigh

/-!
# Fixed normal gap on the whole compact pressure range

The inverse gap attached to the pressure selection survives the
change of units. Use the same shift threshold for the solution and
the compact operator bound. The latter follows by restricting the
compact range to coefficients satisfying the shift inequality.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureWord
open MHD.PressureRows (forward label)
variable {M K H E Y₀ Z₀ : ℝ} {b₀ : Box} {z : Space 2}

def allowance (i : Family) := (fixedSelection i).δ/2

theorem allowance_pos (i : Family) : 0 < allowance i :=
  half_pos (fixedSelection i).positive

theorem AtPoint.shift (h : AtPoint q ρ L κ M u w z) (he : 0 < ε) :
    |(chart u w ρ).J z * (Top.c (chart u w ρ) z).σ| ≤ allowance i := by
  let f := chart u w ρ
  have hp : f.e.ℓ (f.u (f.graph z)) = label z + w.origin := by
    change (branch i ε).ℓ (f.U z) = _
    rw [signed i he]
    exact h.pressure
  have hx : forward f.u f.e.ℓ w.origin (f.graph z) = z := by
    rw [forward,hp,add_sub_cancel_right,f.graph_label]
    change z + (f.Φ z - label z) • db + (label z - f.Φ z) • db = z
    rw [add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  have hv := h.gap.invertible.self_of_nhds
  change ∃ g : Normal.Gap (f.frame (forward f.u f.e.ℓ w.origin (f.graph z))).coeff,
    g.δ = (fixedSelection i).δ at hv
  rw [hx] at hv
  obtain ⟨g,hg⟩ := hv
  rw [allowance,← hg]
  exact g.small

theorem Cell.small (c : Cell q ρ L κ M K b₀ u w) :
    Recovery.Small b₀ (chart u w ρ) (allowance i) :=
  fun s hs v hv => (c.points s hs v hv).shift c.clock.scale.pos

namespace Radius
variable (hr : Radius i κ H)
include hr

theorem inverse (he : 0 < ε) (v : Q) (hv : v ∈ rangeSet κ E) :
    let a := (symbols (branch i ε)).coeff v
    |a.J * a.σ| ≤ allowance i → Nonempty (Normal.Gap a) := by
  intro a hs
  let p : PressureRows.Data := ⟨v.1,v.2.1.1,v.2.1.2,v.2.2.1,v.2.2.2⟩
  have hl : dist (p.U,p.K) (rest,0) < (fixedSelection i).r :=
    lt_of_le_of_lt (show dist (p.U,p.K) (rest,0) ≤ κ from hv.2)
      (by linarith only [hr.pos,hr.small])
  obtain ⟨g,_⟩ := ((fixedSelection i).scaled he.ne').lower p hl hs
  exact ⟨g⟩

theorem recovery (he : 0 < ε)
    (test : StripNorm.UniformTest (symbols (branch i ε)) Top.form (rangeSet κ E) Y₀ Z₀) :
    ∃ B C₁, Recovery.Bounds (branch i ε) rest κ E (allowance i) B Y₀ Z₀ C₁ (rangeSet κ E) := by
  let e := branch i ε
  let v := symbols e
  let T := rangeSet κ E
  obtain ⟨reg,_⟩ := hr.region he E
  have hd (z) (hz : z ∈ T) := (test.regular z hz).smooth
  have hc : ContinuousOn (fderiv ℝ (operator e)) T := fun z hz =>
    ((op_smooth (test.regular z hz)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C₁,hC⟩ := reg.compact.exists_bound_of_continuousOn
    (f := fderiv ℝ (operator e)) hc
  letI : CompactSpace T := isCompact_iff_compactSpace.mp reg.compact
  let f (z : T) := |(v.coeff z.val).J * (v.coeff z.val).σ|
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hs := hd _ z.property
    exact (hs.J.continuousAt.mul hs.σ.continuousAt).abs.comp continuous_subtype_val.continuousAt
  have hk : IsCompact {z : T | f z ≤ allowance i} :=
    (isClosed_le hf continuous_const).isCompact
  have hh : ContinuousOn (fun z : T => Recovery.solve (v.coeff z.val))
      {z : T | f z ≤ allowance i} := by
    intro z hz
    obtain ⟨gap⟩ := hr.inverse he _ z.property hz
    exact ((Recovery.solve_smooth (hd _ z.property) gap).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hh
  exact ⟨max B 1,max C₁ 1,fun ha hb => in_range ha hb,reg.compact,allowance_pos i,
    zero_lt_one.trans_le (le_max_right _ _),zero_lt_one.trans_le (le_max_right _ _),test,
    fun v hv hs => ⟨hr.inverse he _ hv hs,(hB ⟨v,hv⟩ hs).trans (le_max_left _ _)⟩,
    fun v hv => (hC v hv).trans (le_max_left _ _)⟩

end Radius

end MHDFourCusp.Terminal.EntranceCell
end
