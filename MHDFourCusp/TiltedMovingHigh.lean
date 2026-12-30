import MHDFourCusp.TiltedMovingMeasured

/-!
# One spare derivative for compactness of the physical contact graphs

The subcell and the chosen pencil agree exactly with those in
`measured_angular`. The bound is uniform in the perturbation and the
high order, including at all angular seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Source Budget)
open scoped ContDiff

theorem measured_eleven (i : Family) (v : Budget) (ρ L M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {l b : Strip.Point 2} {d r : ℝ}
        {S : Angles → ℝ} {P : Angles → Divergence.Point}
        (h : CenteredPencil u (chart u w ρ) B.start i ε d v l b S P),
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w →
        Dilation.Measured B (chart u w ρ) w 13 L₀ →
        0 < B.start → 0 < r → Icc l b ⊆ Icc B.lo B.hi → l 0 = -r → b 0 = r →
        (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ContDiff ℝ 11 S ∧ ContDiff ℝ 11 (fun z => PressureRows.label (P z)) ∧
        ∀ z : Angles, ‖iteratedFDeriv ℝ 11 S z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ 11 (fun z => PressureRows.label (P z)) z‖ ≤ ε^16 := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i L ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  have hk : 0 < (timingData i).curvature/4 := div_pos (timingData i).curvature_pos (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    v.angular_all i hk (firstCost i L ρ M)] with ε he small solve
  intro R δ κ K H V G Y Z J Λ A W X L₀ n q n₀ B τ a x U ξ u w l b d r S P h cell low
    started hr sub left right lo up
  have src := (cell.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  have start := left_mem_Icc.mpr B.time
  have comparison (y : Icc l b) := low.comparison _ start y (sub y.property)
  obtain ⟨time,_,place,top,_⟩ := solve h started hr left right lo up src rfl
    (fun y => (cell.points B.start start y (sub y.property)).first)
    Regional.planeProj Regional.planeProj_trans w.Φ (fun y => by
      obtain ⟨p,hp⟩ := comparison y
      exact ⟨p,fun α hα => hp.position α (hα.trans (by decide))⟩)
  exact ⟨time,place,top⟩

#print axioms measured_eleven
end MHDFourCusp.Terminal.EntranceCell
end
