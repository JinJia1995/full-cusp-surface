import MHDFourCusp.TiltedCollarActual
import MHDFourCusp.TiltedCollarOpen
import MHDFourCusp.TiltedCollarStart

/-!
# Uniform open neighborhoods and mixed collar derivatives for the actual field

This applies to every periodic position of the same physical pressure
chart that has been reached on the closed spatial cell. Pointwise
regularity on the cell is enough. The entrance and the two lateral
boundaries are included.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9200
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology ClockVariation
open Cusp.Cartesian (time spaceProj)
open Cusp.FullCover (Angles Slope)
open MHD.PressureRows (Selection Axis dy)
open MHD.CartesianEnergy (perturbedProblem cylinder mem_cell)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (atLabel torusProfile torusProfile_smooth
  entranceClock entranceClock_zero entranceClock_smooth uniformClockCost)

def collarBudget (m : ℕ) (A C : ℝ) := uniformClockCost m (Collar.wordPrice m A C)

theorem collarBudget_nonneg (m : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 ≤ collarBudget m A C := by
  unfold collarBudget uniformClockCost Collar.wordPrice
  positivity

theorem SideControl.endpoints
    {ε δ Δ η ρ A D C R : ℝ} {m : ℕ} {B : Box} {i : Family}
    {τ a x : Family → ℝ} {U : PlaneRays.Profile} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
    (sides : SideControl u w ρ δ Δ η A D C m B) (hw : 0 < Δ*ε^2)
    {b : Box} (lo : b.lo = CartesianEnergy.bottom (Δ*ε^2))
    (hi : b.hi = CartesianEnergy.top (Δ*ε^2)) :
    let f := chart u w ρ
    ∀ z ∈ Icc b.lo b.hi, ∀ v,
      (z 0 = b.lo 0 ∧ v = w.Φ (B.start,b.lo 0)) ∨
      (z 0 = b.hi 0 ∧ v = w.Φ (B.start,b.hi 0)) →
      |f.Φ (event B.start z)-v| ≤ price i ρ*ε^26 ∧
      Collar.Interior u f.u B.start (ε^8/4) (6*ε^50) ε D (2*m+1)
        (Collar.foot f B.start z) ∧
      ∀ p, B.start ≤ time 2 p → time 2 p-B.start ≤ 6*ε^50 →
        ‖spaceProj 2 p-Collar.foot f B.start z‖ ≤ ε^8/4 → f.u p ∈ Metric.ball rest η := by
  intro f z hz v hv
  have level : |z 0| = Δ*ε^2 := by
    rcases hv with h|h
    · rw [h.1,lo,CartesianEnergy.bottom_zero,abs_neg,abs_of_pos hw]
    · rw [h.1,hi,CartesianEnergy.top_zero,abs_of_pos hw]
  have val : v = w.Φ (B.start,z 0) := by
    rcases hv with h|h <;> rw [h.1,h.2]
  rw [lo,hi] at hz
  have hy : z ∈ cylinder := (mem_cell.mp hz).2
  obtain ⟨disk,range,comp,_⟩ := sides.2 z hy
    (by rw [level]; linarith only [hw]) (level.trans_le sides.1)
  refine ⟨?_,disk,range⟩
  rw [val]
  exact comp.trans (mul_le_mul_of_nonneg_left (half_le_self (by positivity))
    (zero_le_one.trans (price_one i ρ)))

theorem OrderChoice.Setup.collar_regular (p : OrderChoice.Setup) (i : Family)
    {m : ℕ} (hm : 4 ≤ m) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {N q n : ℕ} {F Y Z W X η Δ D : ℝ} {p₀ P : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      SideControl u w p.ρ p.δ Δ η A D C m B →
      ∀ (z : Angles) (d₀ : ℝ) (v : Slope), ε*d₀ ≤ 1/12 → ‖v‖ ≤ d₀ →
      ∀ (Q : PressureRows.Chart) (S : ℝ), S ≤ 2*ε^50 →
      let f := chart u w p.ρ
      let F₀ := entranceClock B.start ε (torusProfile z d₀ v)
      Q.e = f.e → Q.u = f.u →
      (∀ j : Axis, Function.Periodic Q.Φ ((2*Real.pi) • dy j)) →
      (∀ y ∈ Icc B.lo B.hi, Q.Φ =ᶠ[𝓝 (event B.start y)] f.Φ) →
      (∀ s ∈ Ico 0 S, ∀ y ∈ CartesianEnergy.cell (Δ*ε^2), Smooth Q (F₀ (atLabel s y))) →
      ∀ s ∈ Ico 0 S, ∀ y ∈ CartesianEnergy.cell (Δ*ε^2),
        (∀ᶠ b in 𝓝 (atLabel s y), Smooth Q (F₀ b)) ∧
        (Δ*ε^2/4 ≤ |y 0| → ∀ α : Word, 0 < α.length → α.length ≤ m →
          ‖jet α (state Q ∘ F₀) (atLabel s y)‖ ≤ collarBudget m A C ∧
          ‖jet α (Q.Φ ∘ F₀) (atLabel s y)‖ ≤ collarBudget m A C) := by
  have budget := collarBudget_nonneg m hA hC
  have wall := Collar.open_wall_threshold C _ (firstCost i p.L p.ρ (p.M i)) budget
    (show 1 ≤ m by omega)
  filter_upwards [wall,p.open_entrance i] with ε tested entry
  intro N q n F Y Z W X η Δ D p₀ P τ a x T U d ξ u w t B h g hg fit cell sides
    z d₀ v hslope hv Q S cap f F₀ row field per germ run s hs y hy
  have mem := mem_cell.mp hy
  have lower := mem.1.trans sides.1
  have parent : y ∈ Icc B.lo B.hi := by
    rw [fit.left,fit.right]
    exact mem_cell.mpr ⟨lower.trans (half_le_self p.label.le),mem.2⟩
  have h₀ := germ y parent
  obtain ⟨base,agree⟩ := change_position_open row field h₀ (entry h g hg fit y parent)
  have end₀ : s ≤ 2*ε^50 := hs.2.le.trans cap
  have through (r) (hr : r ∈ Icc 0 s) := run r ⟨hr.1,hr.2.trans_lt hs.2⟩ y hy
  constructor
  · rcases hs.1.eq_or_lt with a|positive
    · have start : F₀ (atLabel s y) = event B.start y := by
        rw [← a]
        exact entranceClock_zero _ _ _ _
      have cont : Continuous F₀ := (entranceClock_smooth _ _ (torusProfile_smooth z d₀ v)).continuous
      apply cont.continuousAt.tendsto.eventually
      rw [start]
      exact base
    by_cases far : Δ*ε^2/4 ≤ |y 0|
    · obtain ⟨disk,_,_,_,cuts⟩ := sides.2 y mem.2 far lower
      have close := (cell.points B.start (left_mem_Icc.mpr B.time) y parent).first
      rw [← agree] at close
      exact tested (i := i) z hslope hv ⟨positive,end₀⟩ row row field h₀.eq_of_nhds
        close disk cuts through
    have inside : |y 0| < Δ*ε^2 := by linarith only [not_le.mp far,abs_nonneg (y 0)]
    have periodic (j : Axis) : Function.Periodic Q.u ((2*Real.pi) • dy j) := by
      rw [field]
      exact physical_periodic u j
    exact Collar.neighboring_interior ⟨positive,hs.2⟩ inside per periodic z v d₀ ε B.start
      (run s hs y hy) (fun r hr a ha ang => run r ⟨hr.1.le,hr.2⟩ a (mem_cell.mpr ⟨ha.le,ang⟩))
  · intro far
    obtain ⟨_,_,_,_,cuts⟩ := sides.2 y mem.2 far lower
    exact (cuts z d₀ v hslope hv s ⟨hs.1,end₀⟩ Q row field h₀.eq_of_nhds through).2

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.SideControl.endpoints
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.collar_regular
