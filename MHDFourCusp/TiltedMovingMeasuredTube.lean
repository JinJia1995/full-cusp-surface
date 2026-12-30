import MHDFourCusp.TiltedMovingMeasuredProfile
import MHDFourCusp.TiltedMovingTube

/-!
# Uniform Cartesian tubes on the measured contact graph

The bounds hold for every minimizing label at each time. In particular
they apply to the precise moving center selected by measured_profile.
The physical radius is independent of the varying subcell.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8600
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureRows (db D)
open MHD.PressureWord.Top.Joint.Fiber
open scoped ContDiff

theorem measured_tube (i : Family) (v : Budget) (ρ L M : ℝ) :
    let k := (timingData i).curvature/4
    let c := tubeLow i k
    let C := tubeHigh i v
    let δ₀ := Tube.radius c v.Δ
    0 < δ₀ ∧ ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H₀ V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {p b : Strip.Point 2} {d r : ℝ}
        {S : Angles → ℝ} {P : Angles → Divergence.Point}
        (h : CenteredPencil u (chart u w ρ) B.start i ε d v p b S P),
        HighCell n q ρ δ L κ M K H₀ V G Y Z J Λ n₀ A W X B u w →
        Dilation.Measured B (chart u w ρ) w 13 L₀ →
        0 < B.start → 0 < r → Icc p b ⊆ Icc B.lo B.hi → p 0 = -r → b 0 = r →
        ∀ z : Angles, ∀ t ∈ Ico B.start (B.start+S z),
        ∀ m, Tube.Minimizes (h.spacingAt z t) r m →
        let Φ := h.longitudeAt z t
        let J := h.spacingAt z t
        let η := ε*(B.start+S z-t)
        let L := Tube.lower c
        let U := MHDFourCusp.Tube.upper c C
        (∀ a ∈ Tube.Labels r,
          L*(η+(a-m)^2) ≤ J a ∧ J a ≤ U*(η+(a-m)^2) ∧
          L/3*|a-m|^3 + L*η*|a-m| ≤ |Φ a-Φ m| ∧
          |Φ a-Φ m| ≤ U/3*|a-m|^3 + U*η*|a-m|) ∧
        ∀ x, |x-Φ m| < δ₀*ε^6 →
          let scale := η+|x-Φ m|^((2:ℝ)/3)
          event t x z ∈ u.dom ∧
          l*ε/scale ≤ ‖D db u.sol (event t x z)‖ ∧ ‖D db u.sol (event t x z)‖ ≤ H*ε/scale := by
  intro k c C δ₀
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i L ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  have hk : 0 < k := div_pos (timingData i).curvature_pos (by norm_num)
  have hc : 0 < c := tubeLow_pos i hk
  obtain ⟨l,H,hl,hH,solve⟩ := v.cartesian i hk (firstCost i L ρ M)
  refine ⟨Tube.radius_pos hc v.hΔ,l,H,hl,hH,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,solve]
    with ε he small tubes
  intro R δ κ K H₀ V G Y Z J Λ A W X L₀ n q n₀ B τ a x U ξ u w p b d r S P h cell low
    started hr sub left right z t ht m hm Φ J₀ η L₁ U₁
  have src := (cell.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  have start := left_mem_Icc.mpr B.time
  have entry (y : Icc p b) := (cell.points B.start start y (sub y.property)).first
  obtain ⟨tube,gradient⟩ := tubes h started hr left right src rfl entry z t ht m hm
  refine ⟨tube,?_⟩
  intro x' hx
  apply gradient x'
  refine hx.trans_le ?_
  have width : v.Δ*ε^2 ≤ r := (h.trial z).right.trans_eq right
  calc
    δ₀*ε^6 = Tube.radius c (v.Δ*ε^2) := by unfold δ₀ Tube.radius; ring
    _ ≤ Tube.radius c r := by
      have pos := v.hΔ
      have lower := Tube.lower_pos hc
      unfold Tube.radius
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right width (by norm_num)) 3) (by positivity)

#print axioms measured_tube
end MHDFourCusp.Terminal.EntranceCell
end
