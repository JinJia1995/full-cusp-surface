import MHDFourCusp.TiltedCollarMeasured
import MHDFourCusp.TiltedCollarTransfer
import MHDFourCusp.HighCollarPlaneBuffer

/-!
# Physical disks and pressure rays from an actual entrance cell

The disk cost and the pressure-ray cost are chosen before the amplitude.
Every ray uses the same periodic representative of the maximal solution.
The dependence on the test chart occurs only in the transfer by uniqueness.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology
open Cusp.Cartesian (time spaceProj)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem Ball mem_cell)
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (atLabel)
open ClockVariation

variable {ε D r R ρ L F ζ δ κ η ξ₀ Δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {n n₀ m : ℕ} {B : Box} {A M K H V G Y Z J Λ W X : ℝ}

/-- Results on the same physical field, including at both fixed walls.
The radius used for a wall is larger than the one needed on a single ray. -/
def SideControl (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ δ Δ η A D₁ C₁ : ℝ) (m : ℕ) (B : Box) : Prop :=
  let f := chart u w ρ
  let s := B.start
  Δ*ε^2 ≤ δ/2 ∧
  ∀ z ∈ CartesianEnergy.cylinder, Δ*ε^2/4 ≤ |z 0| → |z 0| ≤ δ/2 →
    Collar.Interior u f.u s (ε^8/4) (6*ε^50) ε D₁ (2*m+1) (Collar.foot f s z) ∧
    (∀ p, s ≤ time 2 p → time 2 p - s ≤ 6*ε^50 →
      ‖spaceProj 2 p - Collar.foot f s z‖ ≤ ε^8/4 → f.u p ∈ Metric.ball rest η) ∧
    |f.Φ (atLabel s z)-w.Φ (s,z 0)| ≤ price i ρ*(ε^26/2) ∧
    (∃ c : PressureRows.Chart, Collar.SideRay f c z m ε s C₁ ∧
      ∀ t ∈ Collar.spanTime s ε, |c.Φ (atLabel t z)-f.Φ (atLabel s z)| ≤ C₁*ε^41) ∧
    Collar.OnCuts f z m s ε C₁ (Fiber.uniformClockCost m (Collar.wordPrice m A C₁))

theorem HighCell.actual_side_threshold (i : Family) {L ρ M δ Δ η A : ℝ}
    (hΔ : 0 < Δ) (hd : 0 < δ) (hw : δ ≤ ρ/4) (hA : 1 ≤ A) (hm : 4 ≤ m)
    (ball : Ball ξ₀) (hη : 0 < η) (hb : η ≤ ξ₀) :
    ∃ D₁ ≥ (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D r R F ζ κ K H V G Y Z J Λ W X : ℝ} {N q p₀ P n n₀ : ℕ}
        {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
        {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
        {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
        FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d →
        EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
        54 ≤ q → 2*m+7 ≤ n → Greatest u → Fits ε (τ i) δ B →
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w →
        SideControl u w ρ δ Δ η A D₁ C₁ m B := by
  have hA₀ := zero_le_one.trans hA
  have hB := sideCost_nonneg i L ρ M
  obtain ⟨D₁,hD,disk⟩ := Collar.disk_threshold_with_range hΔ (lower_pos i)
    (show 0 ≤ (4:ℝ)^(2*m+1+6)*A by positivity) hB (half_lt_self hd)
    hη (ball_safe ball hb) (2*m+1)
  obtain ⟨C₁,hC,side⟩ := Collar.fixed_side_threshold
    (hD.trans (le_max_left D₁ (sideCost i L ρ M))) hm
  have narrow : ∀ᶠ ε in 𝓝 (0:ℝ), Δ*ε^2 < δ/2 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const
      (by simpa using half_pos hd)
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), 6*ε^50 < 1/2 :=
    (continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt continuousAt_const
      (by norm_num)
  refine ⟨D₁,hD,C₁,hC,?_⟩
  filter_upwards [disk,side,eventually_nhdsWithin_of_eventually_nhds narrow,
    eventually_nhdsWithin_of_eventually_nhds short,
    Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with ε cut ray small tiny he
  intro D r R F ζ κ K H V G Y Z J Λ W X N q p₀ P n n₀ C τ a x T U d ξ u w t B
    h g hg hq hn great fit cell
  obtain ⟨hs,sys,data,old⟩ := cell.collar_inputs h g hg hq hw fit
    (show 2*m+1+6 ≤ n by omega) ball hb great
  refine ⟨small.le,?_⟩
  intro z hz far near
  let f := chart u w ρ
  have mem : z ∈ Icc B.lo B.hi := by
    rw [fit.left,fit.right]
    exact mem_cell.mpr ⟨near.trans (half_le_self hd.le),hz⟩
  have start := left_mem_Icc.mpr B.time
  have pt := cell.points B.start start z mem
  have he₁ : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have size := pt.entry_size he₁ hq (cell.clock.upper _ start z mem) (le_max_right D₁ _)
  obtain ⟨disk₀,inside⟩ := cut u f B.start z sys hs data old far near
  have tube := (Collar.Interior.cylinder (q := f) disk₀ he).mono_bound he.1 (le_max_left D₁ (sideCost i L ρ M))
  obtain ⟨c,hc,move⟩ := ray i f z B.start rfl pt.smooth size tube
  have comp : |f.Φ (atLabel B.start z) - w.Φ (B.start,z 0)| ≤ price i ρ*(ε^26/2) := by
    change |f.Φ (PressureEnergy.event B.start z) - _| ≤ _
    rw [space_event]
    exact entrance_position_plane h g hg (by rw [fit.start]; exact h.time.last i)
      (inner_label g.size.1 (abs_le.mp ((fit.labels mem).trans hw))) _
  refine ⟨disk₀,inside,comp,⟨c,hc,move⟩,hc.onCuts hm he₁ tiny.le hA₀ hC pt.smooth ?_ move⟩
  have reg := cell.derivatives.regular B.start start z mem
  intro α ha hb
  exact ⟨reg.packed α (by omega),by rw [Real.norm_eq_abs]; exact reg.position α (by omega) ha⟩

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.actual_side_threshold
