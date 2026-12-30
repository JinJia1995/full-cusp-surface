import MHDFourCusp.LowerMatrixTrace

/-!
# Uniform constants and compression at the original entrance

The fixed incoming cell gives these estimates before a choice of
continuation, existence interval, or terminal estimate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem bottom top)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε R ρ L δ κ K M : ℝ} {q : ℕ} {C τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {B : Box}

theorem initial_upper {f : PressureRows.Chart} (h : TubeBounds ε ρ L K i τ B f)
    (hu : Leading.shift i L ρ * ε ≤ i.k/50) :
    μ B f B.start ≤ (51/50)*i.k*ε^51 := by
  have hε := h.scale.pos
  have hh := mul_le_mul_of_nonneg_right hu (pow_pos hε 51).le
  linarith only [hh,(abs_le.mp h.entrance).2]

structure ReserveSmall (i : Family) (ε ρ L κ M J : ℝ) : Prop where
  close : 2*ε^5 + firstCost i L ρ M * ε ≤ κ
  residual : J*ε^2 + 2*ε^5 ≤ ε
  change : 2*ε^5 ≤ 1

theorem reserve_small (i : Family) (ρ L M J : ℝ) (hκ : 0 < κ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ReserveSmall i ε ρ L κ M J := by
  have hf : ContinuousAt (fun ε : ℝ => 2*ε^5 + firstCost i L ρ M * ε) 0 := by fun_prop
  have hg : ContinuousAt (fun ε : ℝ => J*ε + 2*ε^4) 0 := by fun_prop
  have hh : ContinuousAt (fun ε : ℝ => 2*ε^5) 0 := by fun_prop
  have h₁ := hf.eventually_lt (continuousAt_const (y := κ)) (by simpa using hκ)
  have h₂ := hg.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)
  have h₃ := hh.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h₁.and (h₂.and h₃)),
    self_mem_nhdsWithin] with ε h he
  change 0 < ε at he
  refine ⟨h.1.le,?_,h.2.2.le⟩
  calc
    J*ε^2 + 2*ε^5 = (J*ε + 2*ε^4)*ε := by ring
    _ ≤ ε := mul_le_of_le_one_left he.le h.2.1.le

namespace Compression

structure InitialRate (i : Family) (B : Box) (f : PressureRows.Chart) (ε K : ℝ) : Prop where
  upper : ∀ z ∈ Icc B.lo B.hi, f.J (event B.start z) ≤ 1
  derivative : ∀ z ∈ Icc B.lo B.hi, |jet [none] f.J (event B.start z) + ε*i.k| ≤ K*ε^2

theorem InitialRate.of_cell (h : EntranceTime ε C τ)
    (hh : Fits ε (τ i) δ B) (hd : δ ≤ ρ/4) (hp : 0 < ρ)
    (hr : Rates ε ρ K τ i (actualChart u w ρ t))
    (hc : Cell q ρ L κ M K B u w) : InitialRate i B (chart u w ρ) ε K := by
  refine ⟨hc.clock.upper _ (left_mem_Icc.mpr B.time),?_⟩
  have hi : B.start ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    constructor <;> linarith only [hh.start,h.short,pow_pos h.pos 50]
  intro z hz
  have hl : |z 0| < ρ/2 := (hh.labels hz).trans_lt (by linarith only [hd,hp])
  rw [space_event]
  have he := spacing_germ (u := u) t hi hl (fun j => z j.succ)
  rw [(jet_congr he [none]).eq_of_nhds]
  exact (hr.labels _ hi _ _ hl).1

structure ReadyFace (i : Family) (B : Box) (f : PressureRows.Chart) (δ ε K : ℝ) : Prop
    extends InitialRate i B f ε K where
  left : B.lo = bottom δ
  right : B.hi = top δ
  low : μ B f B.start ≤ (51/50)*i.k*ε^51

theorem ReadyFace.of_cell (h : EntranceTime ε C τ)
    (hh : Fits ε (τ i) δ B) (hd : δ ≤ ρ/4) (hp : 0 < ρ)
    (hr : Rates ε ρ K τ i (actualChart u w ρ t))
    (hc : Cell q ρ L κ M K B u w) (ht : Leading.shift i L ρ * ε ≤ i.k/50) :
    ReadyFace i B (chart u w ρ) δ ε K :=
  ⟨InitialRate.of_cell h hh hd hp hr hc,hh.left,hh.right,initial_upper hc.clock ht⟩

end Compression
end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.initial_upper
#print axioms MHDFourCusp.Terminal.EntranceCell.reserve_small
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.ReadyFace.of_cell
